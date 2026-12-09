import OMAStatements.S_mse_1896502
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1896502.main := by
  intro n
  have key : ∀ m : ℕ, 2 ^ 2 ^ m % 7 = 2 ∨ 2 ^ 2 ^ m % 7 = 4 := by
    intro m
    induction m with
    | zero => norm_num
    | succ k ih =>
      rw [show 2 ^ (k + 1) = 2 ^ k * 2 by ring, pow_mul, Nat.pow_mod]
      rcases ih with h | h <;> rw [h] <;> norm_num
  have e : 2 ^ 2 ^ (n + 1) = (2 ^ 2 ^ n) ^ 2 := by rw [show 2 ^ (n + 1) = 2 ^ n * 2 by ring, pow_mul]
  rw [e]
  have h := key n
  generalize 2 ^ 2 ^ n = A at h ⊢
  rcases h with h | h
  · obtain ⟨q, rfl⟩ : ∃ q, A = 7 * q + 2 := ⟨A / 7, by omega⟩
    exact ⟨7 * q ^ 2 + 5 * q + 1, by ring⟩
  · obtain ⟨q, rfl⟩ : ∃ q, A = 7 * q + 4 := ⟨A / 7, by omega⟩
    exact ⟨7 * q ^ 2 + 9 * q + 3, by ring⟩
