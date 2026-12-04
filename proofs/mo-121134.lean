import OMAStatements.S_mo_121134
import Mathlib


theorem OMA.solution : type_of% @OMA.S_mo_121134.main := by
  intro h
  have h2 := h.mul_continuousOn (g := fun k : ℝ => -(1 + k)) (by fun_prop)
  have h3 : IntervalIntegrable (fun x : ℝ => (x - 1)⁻¹) MeasureTheory.volume (1 / 2) (3 / 2) := by
    refine h2.congr ?_
    intro k hk
    rw [Set.uIoc_of_le (by norm_num)] at hk
    have hk1 : 0 < 1 + k := by linarith [hk.1]
    by_cases hk2 : k = 1
    · subst hk2; norm_num
    · have h1k : (1 : ℝ) - k ≠ 0 := sub_ne_zero.mpr (Ne.symm hk2)
      have hk1' : (k : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr hk2
      have h1k2 : (1 : ℝ) - k ^ 2 ≠ 0 := by
        have : (1 : ℝ) - k ^ 2 = (1 - k) * (1 + k) := by ring
        rw [this]; exact mul_ne_zero h1k hk1.ne'
      field_simp
      ring
  rw [intervalIntegrable_sub_inv_iff] at h3
  rcases h3 with h3 | h3
  · norm_num at h3
  · apply h3
    rw [Set.uIcc_of_le (by norm_num)]
    constructor <;> norm_num
