import OMAStatements.S_mse_1035820
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1035820.main := by
  intro n
  have h : 2 ^ 2 ^ n % 7 = 2 ∨ 2 ^ 2 ^ n % 7 = 4 := by
    induction n with
    | zero => norm_num
    | succ k ih =>
      rw [pow_succ, pow_mul, Nat.pow_mod]
      rcases ih with h | h <;> rw [h] <;> norm_num
  have e : 4 ^ 2 ^ n = (2 ^ 2 ^ n) ^ 2 := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul, mul_comm]
  rw [e]
  generalize 2 ^ 2 ^ n = X at h ⊢
  rcases h with h | h
  · obtain ⟨q, rfl⟩ : ∃ q, X = 7 * q + 2 := ⟨X / 7, by omega⟩
    exact ⟨7 * q ^ 2 + 5 * q + 1, by ring⟩
  · obtain ⟨q, rfl⟩ : ∃ q, X = 7 * q + 4 := ⟨X / 7, by omega⟩
    exact ⟨7 * q ^ 2 + 9 * q + 3, by ring⟩
