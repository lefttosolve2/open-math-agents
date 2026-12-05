import OMAStatements.S_mse_1107545
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1107545.main := by
  intro a b c ha hb hc
  have key : (a + b + c) * (1 / a + 1 / b + 1 / c) = 3 + a / b + b / c + c / a + a / b * (b / c) + b / c * (c / a) + c / a * (a / b) := by
    field_simp
    ring
  have hprod : a / b * (b / c) * (c / a) = 1 := by field_simp
  have hu : 0 < a / b := div_pos ha hb
  have hv : 0 < b / c := div_pos hb hc
  have hw : 0 < c / a := div_pos hc ha
  rw [key]
  generalize a / b = u at hu hprod ⊢
  generalize b / c = v at hv hprod ⊢
  generalize c / a = w at hw hprod ⊢
  have hS0 : 0 < u + v + w := by linarith
  have hS3 : (u + v + w) ^ 3 ≥ 27 := by
    nlinarith [mul_nonneg hS0.le (sq_nonneg (u - v)), mul_nonneg hS0.le (sq_nonneg (v - w)), mul_nonneg hS0.le (sq_nonneg (u - w)),
      mul_nonneg hv.le (sq_nonneg (u - w)), mul_nonneg hu.le (sq_nonneg (v - w)), mul_nonneg hw.le (sq_nonneg (u - v))]
  have hS : 3 ≤ u + v + w := by
    by_contra hlt
    push_neg at hlt
    have := pow_lt_pow_left₀ hlt hS0.le (by norm_num : (3 : ℕ) ≠ 0)
    norm_num at this
    linarith
  nlinarith [sq_nonneg (u - v), sq_nonneg (v - w), sq_nonneg (u - w), mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * (u + v + w) + 3) (by linarith : (0 : ℝ) ≤ u + v + w - 3)]
