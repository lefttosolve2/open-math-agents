import OMAStatements.S_mo_172071
import Mathlib

open OMA.S_mo_172071 Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_172071.main := by
  have hQ : Q = X - C 1 := by
    unfold Q
    rw [C_1]
  have hP : P = C 1 * X ^ 2 + C (-1) * X + C 0 := by
    unfold P
    rw [C_1, C_0, C_neg, C_1]
    ring
  have hdeg : P.degree = 2 := by
    rw [hP]
    exact degree_quadratic one_ne_zero
  refine ⟨by simp [P], by simp [P], ?_, by norm_num [Q], by simp [Q], ?_⟩
  · rw [hQ]
    exact monic_X_sub_C 1
  · rw [discr_of_degree_eq_two hdeg]
    simp [P, coeff_X, coeff_X_pow]
