import OMAStatements.S_mse_4110836
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4110836.main := by
  intro a b c d ha hb hc hd h
  have e : (a ^ 2 - b ^ 2) ^ 2 + (c ^ 2 - d ^ 2) ^ 2 + 2 * (a * b - c * d) ^ 2 = 0 := by linear_combination h
  have h1 : (a ^ 2 - b ^ 2) ^ 2 = 0 := by nlinarith [sq_nonneg (a ^ 2 - b ^ 2), sq_nonneg (c ^ 2 - d ^ 2), sq_nonneg (a * b - c * d)]
  have h2 : (c ^ 2 - d ^ 2) ^ 2 = 0 := by nlinarith [sq_nonneg (a ^ 2 - b ^ 2), sq_nonneg (c ^ 2 - d ^ 2), sq_nonneg (a * b - c * d)]
  have h3 : (a * b - c * d) ^ 2 = 0 := by nlinarith [sq_nonneg (a ^ 2 - b ^ 2), sq_nonneg (c ^ 2 - d ^ 2), sq_nonneg (a * b - c * d)]
  have h1' : a ^ 2 = b ^ 2 := by have := pow_eq_zero_iff (two_ne_zero) |>.mp h1; linarith
  have h2' : c ^ 2 = d ^ 2 := by have := pow_eq_zero_iff (two_ne_zero) |>.mp h2; linarith
  have h3' : a * b = c * d := by have := pow_eq_zero_iff (two_ne_zero) |>.mp h3; linarith
  have hab : a = b := by nlinarith
  have hcd : c = d := by nlinarith
  subst hab hcd
  have hac : a = c := by nlinarith
  exact ⟨rfl, hac, rfl⟩
