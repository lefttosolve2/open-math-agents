import OMAStatements.S_mse_700841
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_700841.main := by
  intro a b ha hb n hn
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hmono : 0 ≤ (a ^ k - b ^ k) * (a - b) := by
      rcases le_total a b with h | h
      · have := pow_le_pow_left₀ ha h k
        nlinarith
      · have := pow_le_pow_left₀ hb h k
        nlinarith
    have h2 : (0 : ℝ) ≤ 2 ^ (k - 1) := by positivity
    have e : (2 : ℝ) ^ (k + 1 - 1) = 2 ^ (k - 1) * 2 := by
      rw [← pow_succ]
      congr 1
      omega
    rw [e, pow_succ (a + b), pow_succ a k, pow_succ b k]
    nlinarith [mul_le_mul_of_nonneg_right ih (add_nonneg ha hb), mul_nonneg h2 hmono]
