import OMAStatements.S_mse_2173455
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2173455.main := by
  intro n
  have e : n ^ 4 + 2 * n ^ 3 + n ^ 2 = (n * (n + 1)) ^ 2 := by ring
  rw [e]
  obtain ⟨k, hk⟩ := Nat.even_mul_succ_self n
  rw [hk]
  exact ⟨k ^ 2, by ring⟩
