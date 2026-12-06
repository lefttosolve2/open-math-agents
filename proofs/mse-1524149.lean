import OMAStatements.S_mse_1524149
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1524149.main := by
  have h : Filter.Tendsto (fun n : ℕ => (-1 : ℝ) ^ n / n) Filter.atTop (nhds 0) := by
    refine squeeze_zero_norm (fun n => ?_) tendsto_one_div_atTop_nhds_zero_nat
    rw [norm_div, norm_pow, norm_neg, norm_one, one_pow, Real.norm_natCast]
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).add h
