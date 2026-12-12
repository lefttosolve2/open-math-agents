import OMAStatements.S_mo_224417

-- Reduction mo-224417.R1 of Fully residually free groups and completion
-- Credit: @para1lel
/-!
A finite topological generating set determines every continuous character of the
profinite completion into the group of order two. The completion adjunction
therefore bounds the abstract binary characters of the original group. A free
quotient of rank `r` gives at least `2^r` such characters by pullback, so the
remaining group-theoretic question concerns fully residually free groups with
uniformly bounded ranks of their finite-rank free quotients.
-/

namespace OMA.R_mo_224417_R1

open CategoryTheory ProfiniteGrp ProfiniteGrp.ProfiniteCompletion
open OMA.S_mo_224417 (IsFullyResiduallyFree)

/-- The finite-generation criterion in terms of a uniform bound on free quotients. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G], IsFullyResiduallyFree G →
    (∃ B : ℕ, ∀ r : ℕ, (∃ f : G →* FreeGroup (Fin r), Function.Surjective f) → r ≤ B) →
    Group.FG G

/-- Finitely many binary characters bound the ranks of finite-rank free quotients. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G], Finite (G →* Multiplicative (ZMod 2)) →
    ∃ B : ℕ, ∀ r : ℕ, (∃ f : G →* FreeGroup (Fin r), Function.Surjective f) → r ≤ B

private theorem finiteHom {P Q : ProfiniteGrp.{0}} [Finite Q] (s : Finset P)
    (hs : (Subgroup.closure (s : Set P)).topologicalClosure = ⊤) : Finite (P ⟶ Q) := by
  let restrict : (P ⟶ Q) → (s → Q) := fun f x => f x
  refine Finite.of_injective restrict ?_
  intro f g hfg
  have agree : Set.EqOn f g (s : Set P) :=
    fun x hx => congrFun hfg (⟨x, hx⟩ : s)
  have subgroupAgree := MonoidHom.eqOn_closure
    (f := f.hom.toMonoidHom) (g := g.hom.toMonoidHom) agree
  have denseAgree := subgroupAgree.closure f.hom.continuous_toFun g.hom.continuous_toFun
  rw [← Subgroup.topologicalClosure_coe, hs] at denseAgree
  ext x
  exact denseAgree (Subgroup.mem_top x)

theorem main : H1 → H2 → type_of% @OMA.S_mo_224417.main := by
  intro discrete rankBound G _ hG ⟨s, hs⟩
  let P := ofFiniteGrp (FiniteGrp.of (Multiplicative (ZMod 2)))
  have : Finite P := inferInstanceAs (Finite (Multiplicative (ZMod 2)))
  have : Finite (completion (GrpCat.of G) ⟶ P) := finiteHom s hs
  have : Finite (GrpCat.of G ⟶ GrpCat.of (Multiplicative (ZMod 2))) :=
    show Finite (GrpCat.of G ⟶ GrpCat.of P) from Finite.of_equiv _ (homEquiv (GrpCat.of G) P)
  apply discrete G hG (rankBound G ?_)
  exact Finite.of_injective GrpCat.ofHom (fun _ _ e => congrArg GrpCat.Hom.hom e)

end OMA.R_mo_224417_R1
