import OMAStatements.S_mo_279946
import Mathlib

/-!
# Proof of MO 279946: Invertibility of complex Vandermonde matrices

By `Matrix.det_vandermonde`, `(Matrix.vandermonde v).det = ∏ i, ∏ j ∈ Ioi i, (v j - v i)`,
which is nonzero iff `v j ≠ v i` for all `i < j`, i.e., iff `v` is injective.
-/

theorem OMA.solution : type_of% @OMA.S_mo_279946.main := by
  intro n v
  rw [Matrix.det_vandermonde, Finset.prod_ne_zero_iff]
  simp only [Finset.mem_univ, forall_true_left, Finset.prod_ne_zero_iff, Finset.mem_Ioi,
    sub_ne_zero]
  constructor
  · intro h i j hij
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact absurd hij (h i j hlt).symm
    · rfl
    · exact absurd hij.symm (h j i hgt).symm
  · intro hinj i j hij heq
    exact hij.ne (hinj heq).symm
