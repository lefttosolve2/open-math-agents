import OMAStatements.S_mo_333764

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_333764.main := by
  rintro n (rfl | rfl)
  · exact ⟨X, -X, 1, by simp, by push_cast; ring⟩
  · refine ⟨1 + 6 * X ^ 3, 1 - 6 * X ^ 3, -6 * X ^ 2, ?_, by push_cast; ring⟩
    have h : ((1 : ℤ[X]) + 6 * X ^ 3).coeff 3 ≠ 0 := by
      rw [show (6 : ℤ[X]) = C 6 by norm_num]
      norm_num [coeff_add, coeff_one, coeff_C_mul, coeff_X_pow]
    exact lt_of_lt_of_le (by decide : 0 < 3) (le_natDegree_of_ne_zero h)
