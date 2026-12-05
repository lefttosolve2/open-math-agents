import OMAStatements.S_mo_354645
import Mathlib



theorem OMA.solution : type_of% @OMA.S_mo_354645.main := by
  intro a b c d f x hdf hbc
  obtain ⟨I1, hI1⟩ : ∃ I1 : ℝ, I1 = ∫ y : ℝ, d y * f y := ⟨_, rfl⟩
  obtain ⟨I2, hI2⟩ : ∃ I2 : ℝ, I2 = ∫ z : ℝ, b z * c z := ⟨_, rfl⟩
  have h1 : ∀ z : ℝ, (∫ y : ℝ, (c z * d y) * f y) = c z * I1 := by
    intro z
    rw [hI1, ← MeasureTheory.integral_const_mul]
    congr 1
    funext y
    ring
  have h2 : ∀ y : ℝ, (∫ z : ℝ, (a x * b z) * (c z * d y)) = (a x * d y) * I2 := by
    intro y
    rw [hI2, ← MeasureTheory.integral_const_mul]
    congr 1
    funext z
    ring
  simp only [h1, h2]
  have h3 : (∫ z : ℝ, (a x * b z) * (c z * I1)) = (a x * I1) * I2 := by
    rw [hI2, ← MeasureTheory.integral_const_mul]
    congr 1
    funext z
    ring
  have h4 : (∫ y : ℝ, ((a x * d y) * I2) * f y) = (a x * I2) * I1 := by
    rw [hI1, ← MeasureTheory.integral_const_mul]
    congr 1
    funext y
    ring
  rw [h3, h4]
  ring
