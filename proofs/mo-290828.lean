import OMAStatements.S_mo_290828
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_290828.main := by
  intro n p hn μ _ _
  have hs : (0 : ℝ) < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  congr 1
  funext s
  unfold OMA.S_mo_290828.largestEigenvalue
  have hc : ((Real.sqrt (n : ℝ))⁻¹) ≠ 0 := (inv_pos.mpr hs).ne'
  have h := spectrum.unit_smul_eq_smul (OMA.S_mo_290828.sampleMatrix n s)
    (Units.mk0 _ hc)
  simp only [Units.smul_def, Units.val_mk0] at h
  rw [h, Real.sSup_smul_of_nonneg (inv_pos.mpr hs).le, smul_eq_mul, div_eq_inv_mul]
