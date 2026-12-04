import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H3 := by
  intro q t h
  have h1 := h t 2
  have hz : t ^ 2 ≤ 4 * (q : ℤ) := by nlinarith
  have hz' : ((t ^ 2 : ℤ) : ℝ) ≤ ((4 * (q : ℤ) : ℤ) : ℝ) := by exact_mod_cast hz
  push_cast at hz'
  have hr : (t : ℝ) ^ 2 ≤ (2 * Real.sqrt (q : ℝ)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    nlinarith
  exact abs_le_of_sq_le_sq hr (by positivity)
