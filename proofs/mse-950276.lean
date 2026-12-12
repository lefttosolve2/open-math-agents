import OMAStatements.S_mse_950276
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_950276.main := by
  intro x y h
  rcases Int.even_or_odd' x with ⟨k, rfl | rfl⟩
  · have e : (2 * k) ^ 2 = 4 * k ^ 2 := by ring
    rw [e] at h
    omega
  · have e : (2 * k + 1) ^ 2 = 4 * (k ^ 2 + k) + 1 := by ring
    rw [e] at h
    omega
