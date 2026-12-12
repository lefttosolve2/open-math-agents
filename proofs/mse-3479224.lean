import OMAStatements.S_mse_3479224
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3479224.main := by
  have hc : Continuous (fun x : ℝ => 3 * x ^ 2 + 2 * x) := by fun_prop
  exact isCompact_Icc.uniformContinuousOn_of_continuous hc.continuousOn
