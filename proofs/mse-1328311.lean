import OMAStatements.S_mse_1328311
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1328311.main := by
  intro a b h
  obtain ⟨k, rfl | rfl⟩ := Int.even_or_odd' a
  · have e : (2 * k) ^ 2 - 4 * b = 4 * (k ^ 2 - b) := by ring
    rw [e] at h
    generalize k ^ 2 - b = t at h
    omega
  · have e : (2 * k + 1) ^ 2 - 4 * b = 4 * (k ^ 2 + k - b) + 1 := by ring
    rw [e] at h
    generalize k ^ 2 + k - b = t at h
    omega
