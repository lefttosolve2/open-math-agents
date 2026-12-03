import OMAStatements.S_mse_1646036
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1646036.main := by
  intro x y
  have h : (|x| + |y|) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := by nlinarith [sq_nonneg (|x| - |y|), sq_abs x, sq_abs y]
  first
    | exact (Real.le_sqrt (by positivity)).mpr h
    | exact le_trans (le_abs_self _) (Real.abs_le_sqrt h)
