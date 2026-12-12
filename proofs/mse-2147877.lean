import OMAStatements.S_mse_2147877
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2147877.main := by
  have h : ∀ n : ℕ, 9 ∣ 5 ^ (2 * n) - 4 ^ (2 * n) := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      have e1 : 5 ^ (2 * (k + 1)) = 25 * 5 ^ (2 * k) := by ring
      have e2 : 4 ^ (2 * (k + 1)) = 16 * 4 ^ (2 * k) := by ring
      have hle : 4 ^ (2 * k) ≤ 5 ^ (2 * k) := Nat.pow_le_pow_left (by norm_num) _
      rw [e1, e2]
      omega
  exact fun n _ => h n
