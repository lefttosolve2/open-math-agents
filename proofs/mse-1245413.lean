import OMAStatements.S_mse_1245413
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1245413.main := by
  intro n A B hA hB h
  exact ⟨fun hu => hB (hu.mul_right_eq_zero.mp h), fun hu => hA (hu.mul_left_eq_zero.mp h)⟩
