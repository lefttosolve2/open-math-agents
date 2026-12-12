import OMAStatements.S_mse_647982
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_647982.main := by
  have aux : ∀ m k : ℕ, m ^ k * (m + k) ≤ (m + 1) ^ k * m := by
    intro m k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, pow_succ]
      nlinarith [Nat.mul_le_mul_right (m + 1) ih, Nat.zero_le (m ^ k * k)]
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have b : 2 * (n + 1) ^ (n + 1) ≤ (n + 1 + 1) ^ (n + 1) := by
      have h := aux (n + 1) (n + 1)
      refine le_of_mul_le_mul_right ?_ (Nat.succ_pos n)
      calc 2 * (n + 1) ^ (n + 1) * (n + 1) = (n + 1) ^ (n + 1) * ((n + 1) + (n + 1)) := by ring
        _ ≤ _ := h
    calc 2 ^ (n + 1) * (n + 1).factorial = 2 * (n + 1) * (2 ^ n * n.factorial) := by
          rw [pow_succ, Nat.factorial_succ]; ring
      _ ≤ 2 * (n + 1) * (n + 1) ^ n := Nat.mul_le_mul_left _ ih
      _ = 2 * (n + 1) ^ (n + 1) := by ring
      _ ≤ _ := b
