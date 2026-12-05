import OMAStatements.S_mse_507537
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_507537.main := by
  intro x n hx hn
  clear hn
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    push_cast
    have hkk : (0 : ℝ) ≤ (k : ℝ) * ((k : ℝ) - 1) := by
      rcases Nat.eq_zero_or_pos k with h | h
      · simp [h]
      · have : (1 : ℝ) ≤ k := by exact_mod_cast h
        nlinarith
    nlinarith [mul_le_mul_of_nonneg_right ih (by linarith : (0 : ℝ) ≤ 1 + x), mul_nonneg hkk (pow_nonneg hx 3)]
