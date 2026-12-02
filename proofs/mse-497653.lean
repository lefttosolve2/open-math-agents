import OMAStatements.S_mse_497653
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_497653.main := by
  intro α β γ f g h
  exact Function.Injective.of_comp h
