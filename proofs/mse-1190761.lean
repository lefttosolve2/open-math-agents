import OMAStatements.S_mse_1190761
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1190761.main := by
  intro x hx
  have h1 : Filter.Tendsto (fun n : ℕ => Real.log x * (1 / (n : ℝ))) Filter.atTop (nhds 0) := by
    have := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (Real.log x)
    simpa using this
  have h2 := (Real.continuous_exp.tendsto 0).comp h1
  rw [Real.exp_zero] at h2
  refine h2.congr (fun n => ?_)
  show Real.exp (Real.log x * (1 / (n : ℝ))) = x ^ (1 / (n : ℝ))
  rw [Real.rpow_def_of_pos hx]
