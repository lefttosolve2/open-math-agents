import OMAStatements.S_mse_1589172
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1589172.main := by
  intro a b c ha hb hc h
  have hprod : (1 + a * b) / (1 + a) * ((1 + b * c) / (1 + b)) * ((1 + a * c) / (1 + c)) = 1 := by
    rw [div_mul_div_comm, div_mul_div_comm, div_eq_one_iff_eq (by positivity)]
    linear_combination (a + b + c + a * b * c) * h
  have hu : 0 < (1 + a * b) / (1 + a) := by positivity
  have hv : 0 < (1 + b * c) / (1 + b) := by positivity
  have hw : 0 < (1 + a * c) / (1 + c) := by positivity
  generalize (1 + a * b) / (1 + a) = u at hu hprod ⊢
  generalize (1 + b * c) / (1 + b) = v at hv hprod ⊢
  generalize (1 + a * c) / (1 + c) = w at hw hprod ⊢
  have hS0 : 0 < u + v + w := by linarith
  have hS3 : (u + v + w) ^ 3 ≥ 27 := by
    nlinarith [mul_nonneg hS0.le (sq_nonneg (u - v)), mul_nonneg hS0.le (sq_nonneg (v - w)), mul_nonneg hS0.le (sq_nonneg (u - w)),
      mul_nonneg hv.le (sq_nonneg (u - w)), mul_nonneg hu.le (sq_nonneg (v - w)), mul_nonneg hw.le (sq_nonneg (u - v))]
  by_contra hlt
  push_neg at hlt
  have := pow_lt_pow_left₀ hlt hS0.le (by norm_num : (3 : ℕ) ≠ 0)
  norm_num at this
  linarith
