import OMAStatements.S_mse_416422
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_416422.main := by
  intro x hx h
  have hs : ((Real.sqrt 5 : ℝ) : ℂ) ^ 2 = 5 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  push_cast at h
  have h2 : x ^ 2 + 1 = (1 + ((Real.sqrt 5 : ℝ) : ℂ)) / 2 * x := by
    have h' := congrArg (· * x) h
    simp only [add_mul, inv_mul_cancel₀ hx] at h'
    linear_combination h'
  have hx5 : x ^ 5 = -1 := by
    linear_combination (x + 1) * (x ^ 2 + 1 + (1 + ((Real.sqrt 5 : ℝ) : ℂ)) / 2 * x - x) * h2
      + (x + 1) * x ^ 2 / 4 * hs
  have h2000 : x ^ 2000 = 1 := by
    rw [show (2000 : ℕ) = 5 * 400 by norm_num, pow_mul, hx5]
    norm_num
  have hz : x ^ (-2000 : ℤ) = 1 := by
    rw [zpow_neg, show (2000 : ℤ) = ((2000 : ℕ) : ℤ) by norm_num, zpow_natCast, h2000, inv_one]
  rw [h2000, hz]
  norm_num
