import OMAStatements.S_mse_3739772
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3739772.main := by
  intro x hx
  have h5 := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  have hq : x ^ 2 - 6 * x + 4 = 0 := by
    rw [hx]
    linear_combination h5
  linear_combination (2 * x + 3) * hq
