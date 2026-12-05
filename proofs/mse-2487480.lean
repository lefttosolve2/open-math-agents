import OMAStatements.S_mse_2487480
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2487480.main := by
  intro x h
  rcases le_or_gt x 0 with hx | hx
  · have h7 : x ^ 7 ≤ 0 := (Odd.pow_nonpos_iff (by decide)).mpr hx
    nlinarith [pow_two_nonneg (x ^ 4), sq_nonneg x]
  · rcases le_or_gt x 1 with hx1 | hx1
    · have h7 : x ^ 7 ≤ 1 := pow_le_one₀ hx.le hx1
      nlinarith [pow_two_nonneg (x ^ 4), sq_nonneg (x - 1 / 2)]
    · have h7 : x ^ 7 ≤ x ^ 8 := pow_le_pow_right₀ hx1.le (by norm_num)
      nlinarith [sq_nonneg (x - 1 / 2)]
