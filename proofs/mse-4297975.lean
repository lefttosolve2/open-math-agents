import OMAStatements.S_mse_4297975
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4297975.main := by
  intro n h
  obtain ⟨k, rfl⟩ := h
  have e : (2 * k + 1) ^ 2 - 1 = 4 * (k * (k + 1)) := by ring
  rw [e]
  obtain ⟨m, hm⟩ := Int.even_mul_succ_self k
  exact ⟨m, by rw [hm]; ring⟩
