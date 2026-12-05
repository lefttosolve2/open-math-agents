import OMAStatements.S_mse_2761408
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2761408.main := by
  intro x
  rcases le_or_gt x 0 with h | h
  · have h9 : x ^ 9 = x * (x ^ 4) ^ 2 := by ring
    have h9n : x * (x ^ 4) ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg _)
    have h12 : 0 ≤ x ^ 12 := by positivity
    have h4 : 0 ≤ x ^ 4 := by positivity
    nlinarith
  · rcases le_or_gt x 1 with h1 | h1
    · have h5 : x ^ 5 ≤ 1 := pow_le_one₀ h.le h1
      nlinarith [mul_nonneg (pow_nonneg h.le 4) (sub_nonneg.2 h5), pow_pos h 12]
    · have h3 : 1 ≤ x ^ 3 := one_le_pow₀ h1.le
      nlinarith [mul_nonneg (pow_nonneg h.le 9) (sub_nonneg.2 h3), mul_nonneg h.le (sub_nonneg.2 h3)]
