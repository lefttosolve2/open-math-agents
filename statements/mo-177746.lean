import Mathlib
/-! # A Zero-Multiplicity Problem Related to Foulkes' Conjecture
https://mathoverflow.net/questions/177746

The Young symmetrizer test for occurrence in characteristic zero: the
symmetrizer annihilates a module exactly when its Specht multiplicity is zero.
Here the module consists of functions on uniform set partitions.
-/
namespace OMA.S_mo_177746
abbrev Cell {r : ℕ} (l : Fin r → ℕ) := (i : Fin r) × Fin (l i)
def col {r} {l : Fin r → ℕ} : Subgroup (Equiv.Perm (Cell l)) where
  carrier := {g | ∀ x, (g x).2.val = x.2.val}
  one_mem' := by simp
  mul_mem' := by intro a b ha hb x; exact (ha (b x)).trans (hb x)
  inv_mem' := by
    intro a ha x
    change (a.symm x).2.val = x.2.val
    exact (ha (a.symm x)).symm.trans (congrArg (fun z : Cell l => z.2.val) (a.apply_symm_apply x))
def row {r} {l : Fin r → ℕ} : Subgroup (Equiv.Perm (Cell l)) where
  carrier := {g | ∀ x, (g x).1 = x.1}
  one_mem' := by simp
  mul_mem' := by intro a b ha hb x; exact (ha (b x)).trans (hb x)
  inv_mem' := by
    intro a ha x
    change (a.symm x).1 = x.1
    exact (ha (a.symm x)).symm.trans (congrArg Sigma.fst (a.apply_symm_apply x))
abbrev Blocks {r} (l : Fin r → ℕ) (k n : ℕ) := {P : Setoid (Cell l) // Nat.card (Quotient P) = n ∧ ∀ x, Nat.card {y // P.r x y} = k}
noncomputable def pull {r} {l : Fin r → ℕ} {k n} (P : Blocks l k n) (g : Equiv.Perm (Cell l)) : Blocks l k n :=
  ⟨Setoid.comap g P.val, by
    constructor
    · exact (Nat.card_congr (Quotient.congr g (by intro a b; rfl))).trans P.property.1
    · intro x
      exact (Nat.card_congr (g.subtypeEquiv (p := fun y => P.val.r (g x) (g y)) (q := fun y => P.val.r (g x) y) (by simp))).trans (P.property.2 _)⟩
open Classical in
noncomputable def young {r} {l : Fin r → ℕ} {k n} (v : Blocks l k n → ℂ) (P : Blocks l k n) : ℂ :=
  ∑ c : col (l := l), ∑ a : row (l := l), (c.val.sign : ℤ) * v (pull P (c.val * a.val))
theorem main : ∀ (k n r : ℕ) (l : Fin r → ℕ), Antitone l → (∀ i, 0 < l i) → (∑ i, l i) = k*n → n < r → ∀ (v : Blocks l k n → ℂ) (P : Blocks l k n), young v P = 0 := by sorry
end OMA.S_mo_177746
