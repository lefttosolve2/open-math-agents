import OMAStatements.S_mse_2791285
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2791285.main := by
  refine ⟨fun x y hxy => ?_, fun x h => ?_⟩
  · have hu2 : Real.sqrt (x ^ 2 + 1) ^ 2 = x ^ 2 + 1 := Real.sq_sqrt (by positivity)
    have hv2 : Real.sqrt (y ^ 2 + 1) ^ 2 = y ^ 2 + 1 := Real.sq_sqrt (by positivity)
    have hu0 : 0 ≤ Real.sqrt (x ^ 2 + 1) := Real.sqrt_nonneg _
    have hv0 : 0 ≤ Real.sqrt (y ^ 2 + 1) := Real.sqrt_nonneg _
    set u := Real.sqrt (x ^ 2 + 1) with hu
    set v := Real.sqrt (y ^ 2 + 1) with hv
    have hne : x - y ≠ 0 := sub_ne_zero.mpr hxy
    have hd : 0 < (x - y) ^ 2 := by positivity
    have hsq : (u * v) ^ 2 = (1 + x * y) ^ 2 + (x - y) ^ 2 := by
      rw [mul_pow, hu2, hv2]
      ring
    have huv0 : 0 ≤ u * v := mul_nonneg hu0 hv0
    have huv : 1 + x * y < u * v := by
      by_contra hc
      push_neg at hc
      have h1 : 0 ≤ 1 + x * y := le_trans huv0 hc
      nlinarith [mul_nonneg (sub_nonneg.mpr hc) (add_nonneg huv0 h1)]
    have hlt : |u - v| < |x - y| := sq_lt_sq.mp (by nlinarith)
    have e : (x + u) / 2 - (y + v) / 2 = ((x - y) + (u - v)) / 2 := by ring
    rw [e, abs_div, abs_two]
    have := abs_add_le (x - y) (u - v)
    rw [div_lt_iff₀ (by norm_num)]
    linarith
  · have hs : Real.sqrt (x ^ 2 + 1) = x := by linarith
    have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ x ^ 2 + 1 by positivity)
    rw [hs] at h2
    linarith
