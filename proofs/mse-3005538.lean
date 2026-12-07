import OMAStatements.S_mse_3005538
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3005538.main := by
  intro a b ha
  have hl : 0 < Real.log (1 + a) := Real.log_pos (by linarith)
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero b (Real.log (1 + a)) hl).comp
    tendsto_natCast_atTop_atTop
  refine h.congr (fun n => ?_)
  show (n : ℝ) ^ b * Real.exp (-Real.log (1 + a) * n) = (n : ℝ) ^ b / (1 + a) ^ n
  rw [neg_mul, Real.exp_neg, mul_comm (Real.log (1 + a)) (n : ℝ), Real.exp_nat_mul,
    Real.exp_log (by linarith), div_eq_mul_inv]
