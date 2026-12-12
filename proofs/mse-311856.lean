import OMAStatements.S_mse_311856
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_311856.main := by
  intro x
  constructor
  · intro h
    have hx0 : 0 ≤ x := by rw [← h]; exact Real.sqrt_nonneg _
    have hw := Real.sq_sqrt (show (0 : ℝ) ≤ 3 + x by linarith)
    have hw0 := Real.sqrt_nonneg (3 + x)
    generalize Real.sqrt (3 + x) = w at hw hw0 h
    have hpos : 0 ≤ 3 - w := by
      by_contra hneg
      push_neg at hneg
      have h0 : Real.sqrt (3 - w) = 0 := Real.sqrt_eq_zero'.mpr hneg.le
      rw [h0] at h
      nlinarith
    have h2 := Real.sq_sqrt hpos
    rw [h] at h2
    have hw' : w = 3 - x ^ 2 := by linarith
    have hfac : (x ^ 2 - x - 3) * (x - 1) * (x + 2) = 0 := by
      have h5 : (3 - x ^ 2) ^ 2 = 3 + x := by rw [← hw']; exact hw
      linear_combination h5
    rcases mul_eq_zero.mp hfac with h4 | h4
    · rcases mul_eq_zero.mp h4 with h5 | h5
      · exfalso
        have hle : x ≤ 0 := by nlinarith
        nlinarith [mul_nonneg hx0 (by linarith : (0 : ℝ) ≤ -x)]
      · linarith
    · linarith
  · intro h
    rw [h, show (3 : ℝ) + 1 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
      show (3 : ℝ) - 2 = 1 by norm_num, Real.sqrt_one]
