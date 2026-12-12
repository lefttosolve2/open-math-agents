import OMAStatements.S_mse_2473680
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2473680.main := by
  intro a ha
  simpa using (tendsto_const_nhds : Filter.Tendsto (fun _ : ℕ => a) Filter.atTop (nhds a)).rpow (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)) (Or.inl ha.ne')
