import OMAStatements.S_mse_3099668
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3099668.main := by
  intro P Q
  by_cases hp : P
  · right
    exact fun _ => hp
  · left
    exact fun h => absurd h hp
