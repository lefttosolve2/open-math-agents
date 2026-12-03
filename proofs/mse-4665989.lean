import OMAStatements.S_mse_4665989
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4665989.main := by
  intro n m l h
  have h1 : (n - m) ^ 2 = 0 := by nlinarith [sq_nonneg (n - m), sq_nonneg (m - l), sq_nonneg (n - l)]
  have h2 : (m - l) ^ 2 = 0 := by nlinarith [sq_nonneg (n - m), sq_nonneg (m - l), sq_nonneg (n - l)]
  have a1 : n - m = 0 := by first | exact (pow_eq_zero_iff two_ne_zero).mp h1 | exact pow_eq_zero h1
  have a2 : m - l = 0 := by first | exact (pow_eq_zero_iff two_ne_zero).mp h2 | exact pow_eq_zero h2
  exact ⟨by linarith, by linarith⟩
