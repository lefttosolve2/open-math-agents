import OMAStatements.S_mse_2913438
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2913438.main := by
  intro x
  rcases le_or_gt 0 x with h | h
  · rw [abs_of_nonneg h]
    constructor <;> intro h' <;> linarith
  · rw [abs_of_neg h]
    constructor <;> intro h' <;> linarith
