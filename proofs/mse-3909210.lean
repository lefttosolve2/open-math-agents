import OMAStatements.S_mse_3909210
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3909210.main := by
  intro a b ha hb
  rcases lt_trichotomy a 1 with h | h | h
  · have h0 : a = 0 := by omega
    subst h0
    nlinarith [sq_nonneg b]
  · subst h
    rcases le_or_gt b 1 with h1 | h1
    · interval_cases b <;> norm_num
    · nlinarith [mul_nonneg (by omega : (0 : ℤ) ≤ b - 1) (by omega : (0 : ℤ) ≤ b - 2)]
  · nlinarith [sq_nonneg (2 * b - 3 * a), mul_nonneg (by omega : (0 : ℤ) ≤ a) (by omega : (0 : ℤ) ≤ 11 * a - 12)]
