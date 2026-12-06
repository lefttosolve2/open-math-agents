import OMAStatements.S_mo_387097
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_387097.main := by
  intro A h
  simp [A, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_three] at h
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num), Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num),
    Real.sq_sqrt (show (0:ℝ) ≤ 8 by norm_num)]
