import Mathlib.CategoryTheory.Sites.Sheaf
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Algebra.Group.Subgroup.Defs

open CategoryTheory

namespace OMA.S_mo_224882

/-- A finite `S`-sorted atom context `(U, s)`, presented skeletally via `U = Fin len` and
sort assignment `sort : Fin len → S`. -/
structure AtomCtx (S : Type) where
  len : ℕ
  sort : Fin len → S

/-- A sort-preserving injective renaming between finite `S`-sorted atom contexts. -/
structure AtomCtxHom {S : Type} (c d : AtomCtx S) where
  toFun : Fin c.len → Fin d.len
  injective : Function.Injective toFun
  map_sort : ∀ i : Fin c.len, d.sort (toFun i) = c.sort i

instance (S : Type) : SmallCategory (AtomCtx S) where
  Hom := AtomCtxHom
  id _ := ⟨id, Function.injective_id, fun _ => rfl⟩
  comp f g :=
    ⟨g.toFun ∘ f.toFun, g.injective.comp f.injective,
      fun i => (g.map_sort (f.toFun i)).trans (f.map_sort i)⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- The group of sort-preserving finitary permutations of the `S`-sorted set of atoms
`S × ℕ` (countably infinitely many atoms of each sort). -/
def AtomPerm (S : Type) : Subgroup (Equiv.Perm (S × ℕ)) where
  carrier := {π | (∀ a : S × ℕ, (π a).1 = a.1) ∧ Set.Finite {a : S × ℕ | π a ≠ a}}
  one_mem' := ⟨fun _ => rfl, Set.finite_empty.subset (fun _ h => h rfl)⟩
  mul_mem' {σ τ} hσ hτ :=
    ⟨fun a => (hσ.1 (τ a)).trans (hτ.1 a),
      (hσ.2.union hτ.2).subset (fun _ ha =>
        Classical.byContradiction (fun h =>
          ha ((congrArg σ (Classical.not_not.mp (fun h2 => h (Or.inr h2)))).trans
            (Classical.not_not.mp (fun h1 => h (Or.inl h1))))))⟩
  inv_mem' {σ} hσ :=
    ⟨fun a => (hσ.1 (σ⁻¹ a)).symm.trans (congrArg Prod.fst (σ.apply_symm_apply a)),
      hσ.2.subset (fun _ ha h =>
        ha (σ.injective ((σ.apply_symm_apply _).trans h.symm)))⟩

/-- An `S`-sorted nominal set: a set with a finitely supported action of `AtomPerm S`. -/
structure NominalSet (S : Type) where
  carrier : Type
  action : MulAction (AtomPerm S) carrier
  finitely_supported : ∀ x : carrier, ∃ A : Finset (S × ℕ),
    ∀ π : AtomPerm S, (∀ a ∈ A, (π : Equiv.Perm (S × ℕ)) a = a) → action.smul π x = x

/-- An equivariant map between `S`-sorted nominal sets. -/
structure NominalHom {S : Type} (X Y : NominalSet S) where
  toFun : X.carrier → Y.carrier
  map_smul' : ∀ (π : AtomPerm S) (x : X.carrier),
    toFun (X.action.smul π x) = Y.action.smul π (toFun x)

instance (S : Type) : Category (NominalSet S) where
  Hom := NominalHom
  id _ := ⟨id, fun _ _ => rfl⟩
  comp f g :=
    ⟨g.toFun ∘ f.toFun,
      fun π x =>
        (congrArg g.toFun (f.map_smul' π x)).trans (g.map_smul' π (f.toFun x))⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- For every type of sorts `S`, the nonempty sieves form the atomic Grothendieck topology
`J` on `(AtomCtx S)ᵒᵖ` (the opposite of the category `𝕀 ↓ S` of finite `S`-sorted sets and
sort-preserving injections), and the topos of sheaves `Sheaf J Type` is equivalent to the
category `NominalSet S` of `S`-sorted nominal sets. -/
theorem main :
    ∀ (S : Type),
      ∃ (J : GrothendieckTopology (AtomCtx S)ᵒᵖ),
        (∀ (X : (AtomCtx S)ᵒᵖ) (R : Sieve X),
          R ∈ J X ↔ ∃ (Y : (AtomCtx S)ᵒᵖ) (f : Y ⟶ X), R f) ∧
        Nonempty (NominalSet S ≌ Sheaf J Type) := by
  sorry

end OMA.S_mo_224882
