import OMAStatements.S_mse_2164771
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2164771.main := by
  intro n hn
  constructor
  · rintro ⟨m, hm⟩
    have hk0 : 0 ≤ |m| := abs_nonneg m
    have hm' : (n : ℤ) ^ 2 + 4 * n - 8 = |m| ^ 2 := by rw [sq_abs]; exact hm
    generalize |m| = k at hk0 hm'
    have hn' : (2 : ℤ) ≤ n := by exact_mod_cast hn
    have hlt : k < (n : ℤ) + 2 := by nlinarith
    rcases (show k = (n : ℤ) + 1 ∨ k ≤ n by omega) with h | h
    · rw [h] at hm'
      have : 2 * (n : ℤ) = 9 := by linear_combination hm'
      omega
    · have : (n : ℤ) ≤ 2 := by nlinarith [mul_le_mul h h hk0 (by positivity)]
      omega
  · rintro rfl
    exact ⟨2, by norm_num⟩
