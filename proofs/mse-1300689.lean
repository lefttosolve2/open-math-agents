import OMAStatements.S_mse_1300689
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1300689.main := by
  intro a ha
  have hr : ‖Real.exp (-a)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_lt_one_iff.mpr (by linarith)
  have h := summable_pow_mul_geometric_of_norm_lt_one 1 hr
  refine h.congr (fun n => ?_)
  show (n : ℝ) ^ 1 * Real.exp (-a) ^ n = (n : ℝ) * Real.exp (-(n : ℝ) * a)
  rw [pow_one, ← Real.exp_nat_mul, show (n : ℝ) * -a = -(n : ℝ) * a by ring]
