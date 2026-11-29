import OMAStatements.S_mo_34351

open MeasureTheory

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_34351.main) := by
  intro h
  let μ : Measure Bool :=
    (2 : ENNReal)⁻¹ • Measure.dirac true + (2 : ENNReal)⁻¹ • Measure.dirac false
  have : IsProbabilityMeasure μ := ⟨by simp [μ, ENNReal.inv_two_add_inv_two]⟩
  let X : Bool → ℝ := fun b => if b then 1 else 0
  have hinteg : ∀ f : Bool → ℝ, ∫ ω, f ω ∂μ = (f true + f false) / 2 := by
    intro f
    have h2 : (2 : ENNReal)⁻¹ ≠ ⊤ :=
      (lt_of_le_of_lt (le_self_add.trans_eq ENNReal.inv_two_add_inv_two) ENNReal.one_lt_top).ne
    have ht : Integrable f ((2 : ENNReal)⁻¹ • Measure.dirac true) :=
      (Integrable.of_finite (μ := Measure.dirac true)).smul_measure h2
    have hf : Integrable f ((2 : ENNReal)⁻¹ • Measure.dirac false) :=
      (Integrable.of_finite (μ := Measure.dirac false)).smul_measure h2
    rw [show μ = (2 : ENNReal)⁻¹ • Measure.dirac true + (2 : ENNReal)⁻¹ • Measure.dirac false
      from rfl, integral_add_measure ht hf, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac]
    simp [smul_eq_mul]
    ring
  have hle := h Bool μ X X 1 (measurable_of_countable X) (measurable_of_countable X)
    Integrable.of_finite Integrable.of_finite Integrable.of_finite
  rw [hinteg, hinteg] at hle
  simp [X, Real.exp_add] at hle
  have he : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  nlinarith
