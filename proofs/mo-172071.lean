import OMAStatements.S_mo_172071
import Mathlib

open Polynomial OMA.S_mo_172071

theorem OMA.solution : type_of% @OMA.S_mo_172071.main := by
  have hd : P.degree = 2 := by
    unfold P
    rw [degree_sub_eq_left_of_degree_lt]
    · norm_num
    · norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [P, eval_sub, eval_pow]
  · norm_num [P, eval_sub, eval_pow]
  · simpa [Q] using (monic_X_sub_C (1 : ℚ))
  · norm_num [Q, eval_sub]
  · norm_num [Q, coeff_sub]
  · rw [discr_of_degree_eq_two hd]
    norm_num [P, coeff_sub, coeff_X_pow, coeff_X]
