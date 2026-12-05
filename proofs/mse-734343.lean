import OMAStatements.S_mse_734343
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_734343.main := by
  intro a b ha hb
  have hab : ‖a * (starRingEnd ℂ) b‖ < 1 := by
    rw [norm_mul, Complex.norm_conj]
    nlinarith [norm_nonneg a, norm_nonneg b, mul_nonneg (norm_nonneg a) (by linarith : (0 : ℝ) ≤ 1 - ‖b‖)]
  have hd : 0 < ‖1 + a * (starRingEnd ℂ) b‖ := by
    have := norm_sub_norm_le (1 : ℂ) (-(a * (starRingEnd ℂ) b))
    rw [norm_neg, sub_neg_eq_add, norm_one] at this
    linarith
  have key : ‖1 + a * (starRingEnd ℂ) b‖ ^ 2 - ‖a + b‖ ^ 2 = (1 - ‖a‖ ^ 2) * (1 - ‖b‖ ^ 2) := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.one_re, Complex.one_im]
    ring
  have h1 : 0 < (1 - ‖a‖ ^ 2) * (1 - ‖b‖ ^ 2) :=
    mul_pos (by nlinarith [norm_nonneg a]) (by nlinarith [norm_nonneg b])
  rw [norm_div, div_lt_one hd]
  nlinarith [key, h1, norm_nonneg (a + b), hd]
