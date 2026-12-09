import OMAStatements.S_mse_2721648
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2721648.main := by
  intro E _ _ x y h a b ha hb
  rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  apply le_antisymm
  · have h1 := norm_add_le (a • x) (b • y)
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb] at h1
    exact h1
  · rcases le_total b a with hba | hab
    · have e : a • (x + y) = (a • x + b • y) + (a - b) • y := by
        rw [smul_add, sub_smul]
        abel
      have h1 : ‖a • (x + y)‖ ≤ ‖a • x + b • y‖ + ‖(a - b) • y‖ := by
        rw [e]
        exact norm_add_le _ _
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg (sub_nonneg.mpr hba), h] at h1
      linarith
    · have e : b • (x + y) = (a • x + b • y) + (b - a) • x := by
        rw [smul_add, sub_smul]
        abel
      have h1 : ‖b • (x + y)‖ ≤ ‖a • x + b • y‖ + ‖(b - a) • x‖ := by
        rw [e]
        exact norm_add_le _ _
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hb, Real.norm_of_nonneg (sub_nonneg.mpr hab), h] at h1
      linarith
