import OMAStatements.S_mo_34351

open MeasureTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_34351.main) := by
  intro H
  let μ : Measure Bool := (2⁻¹ : ENNReal) • (Measure.dirac true + Measure.dirac false)
  haveI : IsProbabilityMeasure μ := ⟨by
    simp only [μ, Measure.smul_apply, Measure.add_apply, measure_univ, smul_eq_mul]
    rw [← two_mul, ← mul_assoc]; norm_num [ENNReal.inv_mul_cancel]⟩
  let X : Bool → ℝ := fun b => if b then 1 else 0
  have h := H Bool μ X X 1 (measurable_of_finite _) (measurable_of_finite _)
    .of_finite .of_finite .of_finite
  have hi (f : Bool → ℝ) : ∫ b, f b ∂μ = (f true + f false) / 2 := by
    rw [integral_smul_measure, integral_add_measure .of_finite .of_finite, integral_dirac, integral_dirac]
    simp [ENNReal.toReal_inv]; ring
  simp only [hi, X, if_true, if_false, Bool.false_eq_true, one_mul, add_zero, Real.exp_zero, Real.exp_add] at h
  have := Real.add_one_lt_exp (x := (1 : ℝ)) one_ne_zero
  nlinarith
