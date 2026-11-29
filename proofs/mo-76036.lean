import OMAStatements.S_mo_76036
import Mathlib

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_76036.main := by
  intro M l h
  have hd := Matrix.det_eq_sign_charpoly_coeff M
  have ht := Matrix.trace_eq_neg_charpoly_coeff M
  have e : (X - C (l 0)) * (X - C (l 1)) = X ^ 2 - C (l 0 + l 1) * X + C (l 0 * l 1) := by
    simp only [C_add, C_mul]; ring
  rw [h, e] at hd ht
  simp [coeff_X, coeff_C, coeff_X_pow] at hd ht
  rw [Matrix.trace_fin_two] at ht
  rw [Matrix.det_fin_two] at hd
  have hperm : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  rw [hperm, Finset.prod_pair (by decide)]
  simp only [Matrix.det_fin_two, Matrix.sub_apply, Matrix.diagonal_apply]
  simp
  have h11 : M 1 1 = l 0 + l 1 - M 0 0 := by linear_combination ht
  rw [h11] at hd ⊢
  linear_combination (M 0 0 * (l 0 + l 1 - M 0 0) - M 0 1 * M 1 0 - l 0 * l 1) * hd
