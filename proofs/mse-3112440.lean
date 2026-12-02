import OMAStatements.S_mse_3112440
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3112440.main := by
  intro M _ a b c _ hba hac _
  calc b = b * (a * c) := by rw [hac, mul_one]
    _ = (b * a) * c := by rw [mul_assoc]
    _ = c := by rw [hba, one_mul]
