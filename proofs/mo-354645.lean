import OMAStatements.S_mo_354645
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_354645.main := by
  intro a b c d f x hdf hbc
  -- inner integral on the left: pull out c z
  have h1 : ∀ z : ℝ, (∫ y : ℝ, (c z * d y) * f y) = c z * ∫ y : ℝ, d y * f y := by
    intro z
    rw [← MeasureTheory.integral_const_mul]
    congr 1
    funext y
    ring
  -- inner integral on the right: pull out a x * d y
  have h2 : ∀ y : ℝ, (∫ z : ℝ, (a x * b z) * (c z * d y)) =
      (a x * d y) * ∫ z : ℝ, b z * c z := by
    intro y
    rw [← MeasureTheory.integral_const_mul]
    congr 1
    funext z
    ring
  have L : (∫ z : ℝ, (a x * b z) * (∫ y : ℝ, (c z * d y) * f y)) =
      (a x * ∫ y : ℝ, d y * f y) * ∫ z : ℝ, b z * c z := by
    have e : (fun z : ℝ => (a x * b z) * (∫ y : ℝ, (c z * d y) * f y)) =
        fun z : ℝ => (a x * ∫ y : ℝ, d y * f y) * (b z * c z) := by
      funext z
      rw [h1 z]
      ring
    rw [e, MeasureTheory.integral_const_mul]
  have R : (∫ y : ℝ, (∫ z : ℝ, (a x * b z) * (c z * d y)) * f y) =
      (a x * ∫ z : ℝ, b z * c z) * ∫ y : ℝ, d y * f y := by
    have e : (fun y : ℝ => (∫ z : ℝ, (a x * b z) * (c z * d y)) * f y) =
        fun y : ℝ => (a x * ∫ z : ℝ, b z * c z) * (d y * f y) := by
      funext y
      rw [h2 y]
      ring
    rw [e, MeasureTheory.integral_const_mul]
  rw [L, R]
  ring
