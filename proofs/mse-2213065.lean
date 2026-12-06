import OMAStatements.S_mse_2213065
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2213065.main := by
  intro c r hr
  have h : Filter.Tendsto (fun n : ℕ => c + 1 / r * (1 / (n : ℝ))) Filter.atTop (nhds (c + 1 / r * 0)) :=
    tendsto_const_nhds.add (tendsto_one_div_atTop_nhds_zero_nat.const_mul (1 / r))
  rw [mul_zero, add_zero] at h
  refine h.congr (fun n => ?_)
  rw [one_div_mul_one_div, mul_comm r]
