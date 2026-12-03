import OMAStatements.S_mo_354645

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_354645.main := by
  intro a b c d f x _ _
  have h₁ (z) : (∫ y : ℝ, c z * d y * f y) = c z * ∫ y : ℝ, d y * f y := by
    simp_rw [mul_assoc, integral_const_mul]
  have h₂ (y) : (∫ z : ℝ, (a x * b z) * (c z * d y)) =
      (a x * ∫ z : ℝ, b z * c z) * d y := by
    calc
      _ = ∫ z : ℝ, (a x * (b z * c z)) * d y := by
        apply integral_congr_ae
        filter_upwards with z
        ring
      _ = _ := by rw [integral_mul_const, integral_const_mul]
  simp_rw [h₁,h₂]
  calc
    _ = ∫ z : ℝ, (a x * (b z * c z)) * ∫ y : ℝ, d y * f y := by
      apply integral_congr_ae
      filter_upwards with z
      ring
    _ = (a x * ∫ z : ℝ, b z * c z) * ∫ y : ℝ, d y * f y := by
      rw [integral_mul_const, integral_const_mul]
    _ = ∫ y : ℝ, ((a x * ∫ z : ℝ, b z * c z) * d y) * f y := by
      simp_rw [mul_assoc, integral_const_mul]
