import OMAStatements.S_mse_2193354
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2193354.main := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  have h : 8 * (8 + m) ^ 5 = (8 + m + 4) ^ 5 + (7 * m ^ 5 + 260 * m ^ 4 + 3680 * m ^ 3 + 23680 * m ^ 2 + 60160 * m + 13312) := by
    ring
  rw [h]
  exact Nat.lt_add_of_pos_right (by positivity)
