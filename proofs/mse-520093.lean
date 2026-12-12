import OMAStatements.S_mse_520093
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_520093.main := by
  intro n ⟨m, hm⟩
  have e : n ^ 2 + (n + 1) ^ 2 + (n + 2) ^ 2 + (n + 3) ^ 2 = 4 * (n ^ 2 + 3 * n + 3) + 2 := by ring
  rw [e] at hm
  rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
  · have : 2 * k * (2 * k) = 4 * (k * k) := by ring
    omega
  · have : (2 * k + 1) * (2 * k + 1) = 4 * (k * k + k) + 1 := by ring
    omega
