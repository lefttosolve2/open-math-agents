import OMAStatements.S_mo_273394

open MeasureTheory ProbabilityTheory

theorem OMA.solution : type_of% @OMA.S_mo_273394.main := by
  intro φ hφ β hβ hint
  -- Let μ = gaussianReal 0 1
  set μ : Measure ℝ := gaussianReal 0 1
  -- Show μ is symmetric under negation: Measure.map Neg.neg μ = μ
  have hsymm : Measure.map Neg.neg μ = μ := by
    have h1 := ProbabilityTheory.gaussianReal_map_const_mul (μ := (0 : ℝ)) (v := (1 : NNReal)) (-1 : ℝ)
    simpa [μ, neg_mul, one_mul, neg_one_mul] using h1
  -- Change of variables x ↦ -x: ∫ x, x * φ (β * x) ∂μ = ∫ x, (-x) * φ (β * (-x)) ∂μ
  have hneg_eq : ∫ x, x * φ (β * x) ∂μ = ∫ x, (-x) * φ (β * (-x)) ∂μ := by
    have hmeas : AEStronglyMeasurable (fun x : ℝ => x * φ (β * x)) (Measure.map Neg.neg μ) := by
      rw [hsymm]; exact hint.aestronglyMeasurable
    conv_lhs => rw [← hsymm]
    rw [integral_map (measurable_neg.aemeasurable) hmeas]
  have hint_neg : Integrable (fun x : ℝ => (-x) * φ (β * (-x))) μ := by
    have h1 : Integrable (fun x : ℝ => x * φ (β * x)) (Measure.map Neg.neg μ) := by
      rwa [hsymm]
    exact h1.comp_measurable measurable_neg
  -- Average the two integrals
  have havg : 2 * ∫ x, x * φ (β * x) ∂μ = ∫ x, (x * φ (β * x) + (-x) * φ (β * (-x))) ∂μ := by
    rw [integral_add hint hint_neg, ← hneg_eq]
    ring
  -- Show integrand is strictly positive a.e. (for all x ≠ 0)
  have hpos_ae : ∀ᵐ x ∂μ, 0 < x * φ (β * x) + (-x) * φ (β * (-x)) := by
    have hne0 : ∀ᵐ x ∂μ, x ≠ 0 := by
      rw [ae_iff]
      have hset : {x : ℝ | ¬ x ≠ 0} = {0} := by ext x; simp
      rw [hset]
      have hll : μ ≪ volume := ProbabilityTheory.gaussianReal_absolutelyContinuous 0 (by norm_num)
      exact hll (measure_singleton 0)
    filter_upwards [hne0] with x hx
    rcases lt_or_gt_of_ne hx with hlt | hgt
    · have hbx : 0 < β * (-x) := mul_pos hβ (neg_pos.mpr hlt)
      have hlt_φ := hφ (β * (-x)) hbx
      have heq : -(β * (-x)) = β * x := by ring
      rw [heq] at hlt_φ
      nlinarith
    · have hbx : 0 < β * x := mul_pos hβ hgt
      have hlt_φ := hφ (β * x) hbx
      have heq : -(β * x) = β * (-x) := by ring
      rw [heq] at hlt_φ
      nlinarith
  have hnonneg_ae : ∀ᵐ x ∂μ, 0 ≤ x * φ (β * x) + (-x) * φ (β * (-x)) :=
    hpos_ae.mono fun x hx => le_of_lt hx
  have hzero_not_ae : ¬ (∀ᵐ x ∂μ, x * φ (β * x) + (-x) * φ (β * (-x)) = 0) := by
    intro h0
    have hboth : ∀ᵐ x ∂μ, False := (hpos_ae.and h0).mono fun x ⟨hp, hz⟩ => hp.ne' hz
    have hne : (μ Set.univ) ≠ 0 := by simp [μ]
    have huniv0 : μ Set.univ = 0 := by
      have : (Set.univ : Set ℝ) = {x : ℝ | ¬ False} := by simp
      rw [this]
      exact ae_iff.mp hboth
    exact hne huniv0
  have hint_sum : Integrable (fun x : ℝ => x * φ (β * x) + (-x) * φ (β * (-x))) μ :=
    hint.add hint_neg
  have hge0 : 0 ≤ ∫ x, (x * φ (β * x) + (-x) * φ (β * (-x))) ∂μ :=
    integral_nonneg_of_ae hnonneg_ae
  have hne0_int : ∫ x, (x * φ (β * x) + (-x) * φ (β * (-x))) ∂μ ≠ 0 := by
    intro h0
    exact hzero_not_ae ((integral_eq_zero_iff_of_nonneg_ae hnonneg_ae hint_sum).mp h0)
  have hpos_sum : 0 < ∫ x, (x * φ (β * x) + (-x) * φ (β * (-x))) ∂μ :=
    lt_of_le_of_ne hge0 hne0_int.symm
  linarith
