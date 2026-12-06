import OMAStatements.S_mse_1212191
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1212191.main := by
  apply ContinuousOn.div continuousOn_const Real.continuous_sqrt.continuousOn
  intro x hx
  exact (Real.sqrt_pos.mpr hx).ne'
