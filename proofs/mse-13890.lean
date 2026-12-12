import OMAStatements.S_mse_13890
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_13890.main := by
  have h : ∀ n : ℕ, 3 ^ n % 20 = 1 ∨ 3 ^ n % 20 = 3 ∨ 3 ^ n % 20 = 9 ∨ 3 ^ n % 20 = 7 := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Nat.mul_mod]
      rcases ih with h | h | h | h <;> rw [h] <;> norm_num
  intro n
  rw [Nat.even_iff]
  have := h n
  generalize 3 ^ n = m at this ⊢
  omega
