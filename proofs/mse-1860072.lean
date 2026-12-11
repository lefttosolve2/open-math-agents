import OMAStatements.S_mse_1860072
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1860072.main := by
  intro a b c d h
  have hs : (a - b) ^ 2 + (b - c) ^ 2 + (c - d) ^ 2 = 0 := by linear_combination h
  have h1 : (a - b) ^ 2 = 0 := by nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - d)]
  have h2 : (b - c) ^ 2 = 0 := by nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - d)]
  have h3 : (c - d) ^ 2 = 0 := by nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - d)]
  have g1 := pow_eq_zero_iff two_ne_zero |>.mp h1
  have g2 := pow_eq_zero_iff two_ne_zero |>.mp h2
  have g3 := pow_eq_zero_iff two_ne_zero |>.mp h3
  exact ⟨by linarith, by linarith, by linarith⟩
