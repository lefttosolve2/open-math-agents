import OMAStatements.S_mse_417300
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_417300.main := by
  intro n hn h
  have hpos : 0 < n + 1 := by
    rcases lt_or_gt_of_ne hn with h1 | h1
    · have h2 : 1 / (n + 1) < 0 := div_neg_of_pos_of_neg one_pos h1
      linarith [Real.sqrt_nonneg (n / (n + 1))]
    · exact h1
  have hq : 0 < n / (n + 1) := by
    by_contra hc
    push_neg at hc
    rw [Real.sqrt_eq_zero'.mpr hc] at h
    have h3 : 0 < 1 / (n + 1) := by positivity
    linarith
  have hn0 : 0 < n := by
    have h4 := mul_pos hq hpos
    rwa [div_mul_cancel₀ n hpos.ne'] at h4
  have h2 : (1 / (n + 1)) ^ 2 = n / (n + 1) := by rw [h, Real.sq_sqrt hq.le]
  rw [div_pow, one_pow, div_eq_div_iff (by positivity) hpos.ne'] at h2
  have h4 : (n + 1) * (n ^ 2 + n - 1) = 0 := by linear_combination -h2
  have h3 : n ^ 2 + n - 1 = 0 := by
    rcases mul_eq_zero.mp h4 with h5 | h5
    · exact absurd h5 hn
    · exact h5
  have hs : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  have h6 : (2 * n + 1 - Real.sqrt 5) * (2 * n + 1 + Real.sqrt 5) = 0 := by
    linear_combination 4 * h3 - hs
  rcases mul_eq_zero.mp h6 with h7 | h7
  · linarith
  · linarith
