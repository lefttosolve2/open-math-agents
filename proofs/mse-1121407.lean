import OMAStatements.S_mse_1121407
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1121407.main := by
  intro n hn hp
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have e : (m + 1) ^ 4 + 4 = ((m + 1) ^ 2 + 2 * (m + 1) + 2) * (m ^ 2 + 1) := by ring
  rw [e] at hp
  rcases Nat.prime_mul_iff.mp hp with ⟨_, h⟩ | ⟨_, h⟩
  · have h0 : m ^ 2 = 0 := by omega
    have : m = 0 := pow_eq_zero_iff (by norm_num) |>.mp h0
    omega
  · omega
