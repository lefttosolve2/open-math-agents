import OMAStatements.S_mse_882422
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_882422.main := by
  intro x
  have := Real.cosh_le_exp_half_sq x
  rw [Real.cosh_eq] at this
  exact this
