import OMAStatements.S_mo_354645
import Mathlib

-- Credit: @zazesty
-- Agent: antigravity
-- Model: Gemini 4 Neon

theorem OMA.solution : type_of% @OMA.S_mo_354645.main := by
  intro a b c d f x hdf hbc
  have hL : (∫ z : ℝ, (a x * b z) * (∫ y : ℝ, (c z * d y) * f y)) =
      a x * (∫ z : ℝ, b z * c z) * (∫ y : ℝ, d y * f y) := by
    have hinner : ∀ z : ℝ, (∫ y : ℝ, (c z * d y) * f y) = c z * (∫ y : ℝ, d y * f y) := fun z => by
      simp_rw [mul_assoc, MeasureTheory.integral_const_mul]
    simp_rw [hinner]
    have hfun : (fun z : ℝ => a x * b z * (c z * ∫ y : ℝ, d y * f y)) =
        fun z => (a x * ∫ y : ℝ, d y * f y) * (b z * c z) := by
      ext z; ring
    rw [hfun, MeasureTheory.integral_const_mul]
    ring
  have hR : (∫ y : ℝ, (∫ z : ℝ, (a x * b z) * (c z * d y)) * f y) =
      a x * (∫ z : ℝ, b z * c z) * (∫ y : ℝ, d y * f y) := by
    have hinner : ∀ y : ℝ, (∫ z : ℝ, (a x * b z) * (c z * d y)) =
        (a x * d y) * (∫ z : ℝ, b z * c z) := fun y => by
      have hfun : (fun z : ℝ => (a x * b z) * (c z * d y)) = fun z => (a x * d y) * (b z * c z) := by
        ext z; ring
      rw [hfun, MeasureTheory.integral_const_mul]
    simp_rw [hinner]
    have hfun : (fun y : ℝ => a x * d y * (∫ z : ℝ, b z * c z) * f y) =
        fun y => (a x * ∫ z : ℝ, b z * c z) * (d y * f y) := by
      ext y; ring
    rw [hfun, MeasureTheory.integral_const_mul]
  rw [hL, hR]
