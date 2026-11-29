import OMAStatements.S_mse_4263930
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4263930.main := by
  intro m t r ht hm
  have ha : (0 : ℤ) < 2 ^ r := by positivity
  generalize (2 : ℤ) ^ r = a at *
  rcases le_total a t with h | h
  · rw [min_eq_left h, max_eq_right h] at hm
    rw [min_eq_left h, abs_of_nonpos (by linarith)]
    nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ m + a) (by omega : (0 : ℤ) ≤ t - 1 - m)]
  · rw [min_eq_right h, max_eq_left h] at hm
    rw [min_eq_right h, abs_of_nonneg (by linarith)]
    nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ m + t) (by omega : (0 : ℤ) ≤ a - 1 - m)]
