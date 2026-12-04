import OMAStatements.S_mo_481875
import Mathlib

-- With s = sqrt 29 and u = (5 + s)/2: u^3 = 70 + 13 s, and u * (s - 5)/2 = 1, so
-- u^6 + u^(-6) = (70 + 13 s)^2 + (13 s - 70)^2 = 19602, and 8 * 19602 = 396^2.

theorem OMA.solution : type_of% @OMA.S_mo_481875.main := by
  set s := Real.sqrt 29 with hs_def
  have hs : s ^ 2 = 29 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg 29
  have hu : 0 < (5 + s) / 2 := by positivity
  set v := Real.sqrt ((5 + s) / 2) with hv_def
  have hv : v ^ 2 = (5 + s) / 2 := Real.sq_sqrt hu.le
  have h12 : v ^ 12 = 9801 + 1820 * s := by
    have h6 : v ^ 6 = 70 + 13 * s := by
      have : v ^ 6 = (v ^ 2) ^ 3 := by ring
      rw [this, hv]
      linear_combination ((s + 15) / 8) * hs
    have : v ^ 12 = (v ^ 6) ^ 2 := by ring
    rw [this, h6]
    linear_combination 169 * hs
  have hinv : (9801 + 1820 * s)⁻¹ = 9801 - 1820 * s := by
    apply inv_eq_of_mul_eq_one_right
    linear_combination (-3312400 : ℝ) * hs
  have e1 : v ^ (12 : ℤ) = v ^ 12 := by
    rw [show (12 : ℤ) = ((12 : ℕ) : ℤ) by norm_num, zpow_natCast]
  have e2 : v ^ (-12 : ℤ) = (v ^ 12)⁻¹ := by
    rw [show (-12 : ℤ) = -((12 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast]
  rw [e1, e2, h12, hinv]
  norm_num
