import OMAStatements.S_mse_3076989
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3076989.main := by
  intro a ha
  have hs : Summable (fun k : ℕ => (1 / (k : ℝ)) ^ 2) := by
    simpa [one_div, inv_pow] using Real.summable_one_div_nat_pow.2 (by norm_num : 1 < 2)
  refine Summable.of_norm_bounded (g := fun k => (a k ^ 2 + (1 / (k : ℝ)) ^ 2) / 2) ((ha.add hs).div_const 2) (fun k => ?_)
  rw [Real.norm_eq_abs, div_eq_mul_one_div, abs_mul]
  nlinarith [sq_nonneg (|a k| - |1 / (k : ℝ)|), sq_abs (a k), sq_abs (1 / (k : ℝ))]
