import OMAStatements.S_mo_333764
import Mathlib

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_333764.main := by
  have c9 : (C (9 : ℤ) : ℤ[X]) = 9 := by simp
  have c6 : (C (6 : ℤ) : ℤ[X]) = 6 := by simp
  rintro n (rfl | rfl)
  · refine ⟨C 9 * X ^ 4, 3 * X - 9 * X ^ 4, 1 - 9 * X ^ 3, ?_, ?_⟩
    · rw [natDegree_C_mul_X_pow 4 (9 : ℤ) (by norm_num)]
      norm_num
    · rw [c9]
      push_cast
      ring
  · refine ⟨C 6 * X ^ 3 + 1, 1 - 6 * X ^ 3, -(6 * X ^ 2), ?_, ?_⟩
    · have h : (C (6 : ℤ) * X ^ 3 + 1 : ℤ[X]) = C 6 * X ^ 3 + C 1 := by simp
      rw [h, natDegree_add_C, natDegree_C_mul_X_pow 3 (6 : ℤ) (by norm_num)]
      norm_num
    · rw [c6]
      push_cast
      ring
