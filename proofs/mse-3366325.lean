import OMAStatements.S_mse_3366325
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3366325.main := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have h1 := Nat.self_le_factorial k
  have h2 := Nat.succ_le_of_lt (Nat.factorial_pos k)
  have key : (k + 1) ^ 2 < 4 * Nat.factorial (k + 1) := by
    rw [Nat.factorial_succ]
    nlinarith [Nat.mul_le_mul_left (k + 1) h1, Nat.mul_le_mul_left (k + 1) h2]
  have keyR : ((k + 1 : ℕ) : ℝ) ^ 2 < 4 * (Nat.factorial (k + 1) : ℝ) := by exact_mod_cast key
  rw [Real.lt_sqrt (by positivity)]
  nlinarith [keyR]
