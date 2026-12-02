import OMAReductions.R_mo_499750_R2_H2_R1
import Mathlib

/-! The elementary logarithm inequality bounds growth of the denominator. -/

theorem OMA.solution : OMA.R_mo_499750_R2_H2_R1.H1 := by
  intro a b ha hab
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := ha0.trans_le hab
  have hl2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have hh := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)
    rw [Real.log_inv] at hh
    norm_num at hh ⊢
    linarith
  have hl32 : (5 : ℝ) / 2 ≤ Real.log 32 := by
    rw [show (32 : ℝ) = 2 ^ (5 : ℕ) by norm_num, Real.log_pow]
    norm_num
    linarith
  have hla : (5 : ℝ) / 2 ≤ Real.log a := hl32.trans (Real.log_le_log (by norm_num) ha)
  have hlab := Real.log_le_log ha0 hab
  have hda : 1 ≤ Real.log a - 11/10 := by linarith
  have hdb : 0 < Real.log b - 11/10 := by linarith
  have h := Real.log_le_sub_one_of_pos (div_pos hb0 ha0)
  rw [Real.log_div hb0.ne' ha0.ne'] at h
  have hh : Real.log b - Real.log a ≤ (b-a)/a := by
    refine h.trans_eq ?_
    field_simp
  have hstep := (le_div_iff₀ ha0).mp hh
  have hgain := mul_le_mul_of_nonneg_right hda (sub_nonneg.mpr hab)
  apply (div_le_div_iff₀ (by linarith : 0 < Real.log a - 11/10) hdb).mpr
  nlinarith only [hstep, hgain]
