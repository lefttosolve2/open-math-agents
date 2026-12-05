import OMAStatements.S_mse_332636
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_332636.main := by
  have h3 := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  have hs3 : Real.sqrt 3 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hu := Real.sq_sqrt (show (0:ℝ) ≤ 2 + Real.sqrt 3 by positivity)
  have hv := Real.sq_sqrt (show (0:ℝ) ≤ 2 - Real.sqrt 3 by linarith)
  have huv : Real.sqrt (2 + Real.sqrt 3) * Real.sqrt (2 - Real.sqrt 3) = 1 := by
    rw [← Real.sqrt_mul (show (0:ℝ) ≤ 2 + Real.sqrt 3 by positivity) (2 - Real.sqrt 3), show (2 + Real.sqrt 3) * (2 - Real.sqrt 3) = 1 by linear_combination (-1 : ℝ) * h3, Real.sqrt_one]
  have hsum : Real.sqrt (2 + Real.sqrt 3) + Real.sqrt (2 - Real.sqrt 3) = Real.sqrt 6 := by
    rw [eq_comm, Real.sqrt_eq_iff_eq_sq (by norm_num) (by positivity)]
    linear_combination (-1 : ℝ) * hu + (-1 : ℝ) * hv + (-2 : ℝ) * huv
  rw [hsum, Real.logb, Real.logb, Real.log_sqrt (by norm_num)]
  ring
