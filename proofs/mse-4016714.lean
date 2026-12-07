import OMAStatements.S_mse_4016714
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4016714.main := by
  have key : ∀ n : ℕ, 2 ^ (2 ^ n) % 7 = 2 ∨ 2 ^ (2 ^ n) % 7 = 4 := by
    intro n
    induction n with
    | zero => left; norm_num
    | succ k ih =>
      rw [pow_succ, pow_mul, Nat.pow_mod]
      rcases ih with h | h <;> rw [h] <;> norm_num
  intro n
  have h4 : 4 ^ (2 ^ n) = (2 ^ (2 ^ n)) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  rw [h4]
  obtain ⟨x, hx⟩ : ∃ x, x = 2 ^ (2 ^ n) := ⟨_, rfl⟩
  have hk := key n
  rw [← hx] at hk ⊢
  rcases hk with h | h
  · have e : x = 7 * (x / 7) + 2 := by omega
    rw [e]
    exact ⟨7 * (x / 7) ^ 2 + 5 * (x / 7) + 1, by ring⟩
  · have e : x = 7 * (x / 7) + 4 := by omega
    rw [e]
    exact ⟨7 * (x / 7) ^ 2 + 9 * (x / 7) + 3, by ring⟩
