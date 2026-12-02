import OMAStatements.S_mse_3378873
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3378873.main := by
  intro a b ha hb
  rcases le_total a b with h | h
  · have h3 : a ^ 3 ≤ b ^ 3 := pow_le_pow_left₀ ha h 3
    have h5 : a ^ 5 ≤ b ^ 5 := pow_le_pow_left₀ ha h 5
    nlinarith [mul_nonneg (sub_nonneg.2 h3) (sub_nonneg.2 h5)]
  · have h3 : b ^ 3 ≤ a ^ 3 := pow_le_pow_left₀ hb h 3
    have h5 : b ^ 5 ≤ a ^ 5 := pow_le_pow_left₀ hb h 5
    nlinarith [mul_nonneg (sub_nonneg.2 h3) (sub_nonneg.2 h5)]
