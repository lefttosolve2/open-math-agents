import OMAStatements.S_mo_239190

/-!
# Proof of MathOverflow 239190

We prove both parts of `OMA.S_mo_239190.main`:
1. Exhibiting a concrete finite discrete example: `X = A = ZMod 2` with the discrete topology
   and identity/unit groupoid `𝒢`, together with the free translation action of
   `G = Multiplicative (ZMod 2)`. Both `𝒢` and `𝒢 ⋊ G` are principal (hence essentially principal).
2. Proving Renault's criterion for `𝒢 ⋊ G` to be principal whenever `𝒢` is principal and `G` acts
   freely by groupoid automorphisms: `r(γ) = s(γ) · g` for `g ≠ 1` precisely obstructs
   triviality of the isotropy of `𝒢 ⋊ G`.
-/

namespace OMA.S_mo_239190_proof

open OMA.S_mo_239190 OMA.S_mo_239190.GroupoidData

private def zmod2UnitGroupoid : GroupoidData (ZMod 2) (ZMod 2) where
  r x := x
  s x := x
  unit x := x
  mul x _ := x
  inv x := x

private lemma part_exists :
    ∃ (X A G : Type) (_ : TopologicalSpace X) (_ : TopologicalSpace A) (_ : Group G)
        (_ : MulAction Gᵐᵒᵖ X) (_ : MulAction Gᵐᵒᵖ A) (𝒢 : GroupoidData A X),
        Nontrivial G ∧ 𝒢.IsEtaleGroupoid ∧ LocallyCompactSpace X ∧ T2Space X ∧
        𝒢.Principal ∧ FreeAction G X ∧ IsGroupoidAction G 𝒢 ∧
        (semidirect G 𝒢).Principal ∧ (semidirect G 𝒢).EssentiallyPrincipal := by
  let _instTop : TopologicalSpace (ZMod 2) := ⊥
  have : DiscreteTopology (ZMod 2) := ⟨rfl⟩
  let G := Multiplicative (ZMod 2)
  let zmod2OpAction : MulAction Gᵐᵒᵖ (ZMod 2) :=
    { smul := fun g x => Multiplicative.toAdd g.unop + x
      one_smul := fun x => by
        change Multiplicative.toAdd (1 : (Multiplicative (ZMod 2))ᵐᵒᵖ).unop + x = x
        simp
      mul_smul := fun g₁ g₂ x => by
        change Multiplicative.toAdd g₂.unop + Multiplicative.toAdd g₁.unop + x =
          Multiplicative.toAdd g₁.unop + (Multiplicative.toAdd g₂.unop + x)
        abel }
  let _instAct : MulAction Gᵐᵒᵖ (ZMod 2) := zmod2OpAction
  refine ⟨ZMod 2, ZMod 2, G, ⊥, ⊥, inferInstance, zmod2OpAction, zmod2OpAction,
    zmod2UnitGroupoid, ?_⟩
  have hfree : FreeAction G (ZMod 2) := by
    intro g x hx
    change Multiplicative.toAdd g + x = x at hx
    have h0 : Multiplicative.toAdd g = 0 := by simpa using hx
    exact Multiplicative.toAdd.injective (by simpa using h0)
  have hprinSD : (semidirect G zmod2UnitGroupoid).Principal := by
    rintro ⟨a, g⟩ hEq
    change a = MulOpposite.op g • a at hEq
    have hg : g = 1 := hfree g a hEq.symm
    subst hg
    rfl
  refine ⟨?_, ?_, inferInstance, inferInstance, ?_, hfree, ?_, hprinSD, ?_⟩
  · refine ⟨⟨Multiplicative.ofAdd 0, Multiplicative.ofAdd 1, ?_⟩⟩
    intro h
    have h01 := congrArg Multiplicative.toAdd h
    simp at h01
  · refine ⟨?_, continuous_id, continuous_id, continuous_id, Topology.IsEmbedding.id,
      continuousOn_fst, ?_⟩
    · exact ⟨fun _ => rfl, fun _ => rfl, fun _ _ h => ⟨rfl, h⟩, fun _ _ _ _ _ => rfl,
        fun _ => rfl, fun _ => rfl, fun _ => ⟨rfl, rfl⟩, fun _ => rfl, fun _ => rfl⟩
    · change IsLocalHomeomorph (Homeomorph.refl (ZMod 2))
      exact (Homeomorph.refl (ZMod 2)).isLocalHomeomorph
  · intro a _; rfl
  · intro g
    refine ⟨continuous_of_discreteTopology, continuous_of_discreteTopology, ?_⟩
    repeat' constructor
    all_goals intros; rfl
  · intro F _ _ x hxF
    refine subset_closure ?_
    refine ⟨hxF, ?_⟩
    rintro ⟨a, g⟩ hr hs
    change a = x at hr
    change MulOpposite.op g • a = x at hs
    subst hr
    have hg : g = 1 := hfree g a hs
    subst hg
    rfl

private lemma part_criterion :
    ∀ (X A G : Type) [TopologicalSpace X] [TopologicalSpace A] [Group G]
        [MulAction Gᵐᵒᵖ X] [MulAction Gᵐᵒᵖ A] (𝒢 : GroupoidData A X),
        𝒢.IsEtaleGroupoid → LocallyCompactSpace X → 𝒢.Principal → FreeAction G X →
        IsGroupoidAction G 𝒢 →
        ((semidirect G 𝒢).Principal ↔
          ∀ g : G, g ≠ 1 → ∀ γ : A, 𝒢.r γ ≠ MulOpposite.op g • 𝒢.s γ) := by
  intro X A G _ _ _ _ _ 𝒢 _ _ hprin _ _
  constructor
  · intro hsd g hg γ heq
    have h := hsd (γ, g) heq
    exact hg (congrArg Prod.snd h)
  · intro hno ⟨γ, g⟩ heq
    change 𝒢.r γ = MulOpposite.op g • 𝒢.s γ at heq
    by_cases hg : g = 1
    · subst hg
      have hrs : 𝒢.r γ = 𝒢.s γ := by simpa using heq
      exact Prod.ext (hprin γ hrs) rfl
    · exact absurd heq (hno g hg γ)

private lemma main_proof : type_of% @OMA.S_mo_239190.main :=
  ⟨part_exists, part_criterion⟩

end OMA.S_mo_239190_proof

open OMA.S_mo_239190_proof in
theorem OMA.solution : type_of% @OMA.S_mo_239190.main := main_proof
