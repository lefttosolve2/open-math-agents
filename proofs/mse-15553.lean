import OMAStatements.S_mse_15553
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_15553.main := by
  intro K _ n A B hAB hBA
  constructor
  · calc A * A = A * B * A := by rw [hAB]
      _ = A * (B * A) := by rw [mul_assoc]
      _ = A * B := by rw [hBA]
      _ = A := hAB
  · calc B * B = B * A * B := by rw [hBA]
      _ = B * (A * B) := by rw [mul_assoc]
      _ = B * A := by rw [hAB]
      _ = B := hBA
