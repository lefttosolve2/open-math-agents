import OMAStatements.S_mse_1426030
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1426030.main := by
  have hc : Continuous (fun x : ℝ => Real.sqrt (1 - x ^ 2)) := by
    first
      | fun_prop
      | exact Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2))
  exact isCompact_Icc.uniformContinuousOn_of_continuous hc.continuousOn
