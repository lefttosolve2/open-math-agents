import OMAStatements.S_mse_76130
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_76130.main := by
  intro n
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.factorial_succ]
    push_cast
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hb : (2 : ℝ) ≤ (1 + 1 / ((k : ℝ) + 1)) ^ (k + 1) := by
      have hB := one_add_le_pow_of_two_add_nonneg (show (0 : ℝ) ≤ 2 + 1 / ((k : ℝ) + 1) by positivity) (k + 1)
      have e : (((k + 1 : ℕ) : ℝ)) * (1 / ((k : ℝ) + 1)) = 1 := by
        push_cast
        field_simp
      rw [e] at hB
      linarith
    have e2 : (((k : ℝ) + 1 + 1) / 2) ^ (k + 1) = (((k : ℝ) + 1) / 2) ^ (k + 1) * (1 + 1 / ((k : ℝ) + 1)) ^ (k + 1) := by
      rw [← mul_pow]
      congr 1
      first | (field_simp; done) | (field_simp; ring)
    have hp : 0 ≤ (((k : ℝ) + 1) / 2) ^ (k + 1) := by positivity
    calc ((k : ℝ) + 1) * (Nat.factorial k : ℝ) ≤ ((k : ℝ) + 1) * (((k : ℝ) + 1) / 2) ^ k := by
          exact mul_le_mul_of_nonneg_left ih hk.le
      _ = 2 * (((k : ℝ) + 1) / 2) ^ (k + 1) := by
          rw [pow_succ]
          ring
      _ ≤ (((k : ℝ) + 1) / 2) ^ (k + 1) * (1 + 1 / ((k : ℝ) + 1)) ^ (k + 1) := by nlinarith
      _ = (((k : ℝ) + 1 + 1) / 2) ^ (k + 1) := e2.symm
