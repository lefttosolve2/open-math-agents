import OMAStatements.S_mo_481875
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_481875.main := by
  have hr : Real.sqrt 29 ^ 2 = 29 := Real.sq_sqrt (by norm_num)
  have hr0 : 0 ≤ Real.sqrt 29 := Real.sqrt_nonneg 29
  generalize Real.sqrt 29 = r at hr hr0 ⊢
  have hφ : 0 ≤ (5 + r) / 2 := by positivity
  have hg : Real.sqrt ((5 + r) / 2) ^ 2 = (5 + r) / 2 := Real.sq_sqrt hφ
  generalize Real.sqrt ((5 + r) / 2) = g at hg ⊢
  have h12 : g ^ (12 : ℤ) = ((5 + r) / 2) ^ 6 := by
    have h : g ^ (12 : ℤ) = (g ^ 2) ^ 6 := by
      rw [← pow_mul]
      norm_cast
    rw [h, hg]
  have hprod : ((5 + r) / 2) ^ 6 * ((r - 5) / 2) ^ 6 = 1 := by
    have h : (5 + r) / 2 * ((r - 5) / 2) = 1 := by linear_combination (1 / 4) * hr
    rw [← mul_pow, h, one_pow]
  have hm12 : g ^ (-12 : ℤ) = ((r - 5) / 2) ^ 6 := by
    rw [zpow_neg, h12]
    exact inv_eq_of_mul_eq_one_right hprod
  have hsum : ((5 + r) / 2) ^ 6 + ((r - 5) / 2) ^ 6 = 19602 := by
    linear_combination ((r ^ 4 + 404 * r ^ 2 + 21091) / 32) * hr
  rw [h12, hm12, hsum]
  norm_num
