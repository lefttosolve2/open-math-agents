import OMAStatements.S_mse_2245022
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2245022.main := by
  intro x hx
  have h := Real.sum_le_exp_of_nonneg hx.le 4
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  nlinarith [mul_nonneg (sq_nonneg (x - 2)) (by linarith : (0 : ℝ) ≤ x + 1), h]
