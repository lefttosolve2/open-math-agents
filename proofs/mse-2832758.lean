import OMAStatements.S_mse_2832758
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2832758.main := by
  rintro x y - - ⟨a, rfl⟩ ⟨b, rfl⟩ h
  have e : 4 * (a * b) = 2 := by linear_combination (-1 : ℤ) * h
  have h4 : 4 * (a * b) % 4 = 2 % 4 := by rw [e]
  simp at h4
