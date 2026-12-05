import OMAStatements.S_mse_1753380
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1753380.main := by
  intro a b ha hb n
  induction n with
  | zero => norm_num
  | succ k ih =>
    have hmono : 0 ≤ (a ^ k - b ^ k) * (a - b) := by
      rcases le_total a b with h | h
      · have hk : a ^ k ≤ b ^ k := pow_le_pow_left₀ ha.le h k
        nlinarith
      · have hk : b ^ k ≤ a ^ k := pow_le_pow_left₀ hb.le h k
        nlinarith
    have hp : 0 ≤ (a + b) / 2 := by linarith
    calc ((a + b) / 2) ^ (k + 1) = ((a + b) / 2) ^ k * ((a + b) / 2) := pow_succ _ _
      _ ≤ (a ^ k + b ^ k) / 2 * ((a + b) / 2) := mul_le_mul_of_nonneg_right ih hp
      _ ≤ (a ^ (k + 1) + b ^ (k + 1)) / 2 := by
        rw [pow_succ, pow_succ]
        nlinarith [hmono]
