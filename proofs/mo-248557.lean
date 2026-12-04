import OMAStatements.S_mo_248557
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_248557.main := by
  intro X _ p q a b ha hb
  constructor
  · intro x y
    have h1 : dist p q ≤ dist x p + dist x y + dist y q := by
      have h := dist_triangle4 p x y q
      rw [dist_comm p x] at h
      exact h
    have hxy : 0 ≤ dist x y := dist_nonneg
    have hxp : 0 ≤ dist x p := dist_nonneg
    have hyq : 0 ≤ dist y q := dist_nonneg
    rcases le_total a b with hab | hab
    · rw [min_eq_left hab]
      nlinarith [mul_nonneg (sub_nonneg.mpr hab) hxp, mul_nonneg (sub_nonneg.mpr hab) hyq,
        mul_le_mul_of_nonneg_left h1 ha]
    · rw [min_eq_right hab]
      nlinarith [mul_nonneg (sub_nonneg.mpr hab) hxy, mul_le_mul_of_nonneg_left h1 hb]
  · rcases le_total a b with hab | hab
    · refine ⟨p, q, ?_⟩
      rw [min_eq_left hab]
      simp
    · refine ⟨p, p, ?_⟩
      rw [min_eq_right hab]
      simp
