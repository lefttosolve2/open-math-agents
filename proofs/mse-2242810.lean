import OMAStatements.S_mse_2242810
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2242810.main := by
  intro n h
  have e : (n + 4) ^ 4 + 4 = (n ^ 2 + 6 * n + 10) * (n ^ 2 + 10 * n + 26) := by ring
  rw [e] at h
  rcases Nat.prime_mul_iff.1 h with ⟨_, h2⟩ | ⟨_, h2⟩ <;> nlinarith [Nat.zero_le (n ^ 2), Nat.zero_le n]
