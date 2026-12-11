import OMAStatements.S_mse_4353552
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4353552.main := by
  intro a
  rcases le_total a 0 with h | h
  · have h13 : a ^ 13 ≤ 0 := Odd.pow_nonpos (by decide) h
    have h5 : a ^ 5 ≤ 0 := Odd.pow_nonpos (by decide) h
    have h14 : 0 ≤ a ^ 14 := Even.pow_nonneg (by decide) a
    have h8 : 0 ≤ a ^ 8 := Even.pow_nonneg (by decide) a
    have h2 : 0 ≤ a ^ 2 := sq_nonneg a
    linarith
  · rcases le_total a 1 with h1 | h1
    · have e5 : a ^ 5 ≤ a ^ 2 := pow_le_pow_of_le_one h h1 (by norm_num)
      have e13 : a ^ 13 ≤ a ^ 8 := pow_le_pow_of_le_one h h1 (by norm_num)
      have h14 : 0 < a ^ 14 + (1 - a) := by
        rcases eq_or_lt_of_le h1 with h' | h'
        · rw [h']
          norm_num
        · have : 0 ≤ a ^ 14 := pow_nonneg h 14
          linarith
      linarith
    · have e13 : a ^ 13 ≤ a ^ 14 := pow_le_pow_right₀ h1 (by norm_num)
      have e5 : a ^ 5 ≤ a ^ 8 := pow_le_pow_right₀ h1 (by norm_num)
      have e1 : a ≤ a ^ 2 := by nlinarith
      linarith
