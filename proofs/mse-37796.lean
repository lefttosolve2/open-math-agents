import OMAStatements.S_mse_37796
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_37796.main := by
  have hd := (Real.hasStrictDerivAt_const_rpow (by norm_num : (0 : ℝ) < 3) 0).hasDerivAt
  rw [hasDerivAt_iff_tendsto_slope_zero] at hd
  simp only [zero_add, Real.rpow_zero, one_mul, smul_eq_mul] at hd
  refine hd.congr (fun t => ?_)
  first
  | rw [inv_mul_eq_div]
  | ring
