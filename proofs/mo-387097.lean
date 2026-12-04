import OMAStatements.S_mo_387097
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_387097.main := by
  intro A
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h8 : Real.sqrt 8 ^ 2 = 8 := Real.sq_sqrt (by norm_num)
  have h : Matrix.trace (Matrix.transpose A * A) = 163 / 16 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_three]
    simp [A]
    linear_combination (1 / 16 : ℝ) * h3
  rw [h, h8]
  norm_num
