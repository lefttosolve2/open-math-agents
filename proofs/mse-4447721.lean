import OMAStatements.S_mse_4447721
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4447721.main := by
  intro α β γ f g h
  exact Function.Injective.of_comp h
