import OMAStatements.S_mo_109384

namespace OMA.X_mo_109384
open MeasureTheory ProbabilityTheory

theorem bool_meas (f : Bool → ℝ) : Measurable f := measurable_of_countable f

end OMA.X_mo_109384

open MeasureTheory ProbabilityTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_109384.main) := by
  intro h
  obtain ⟨μ, hμ⟩ : ∃ μ : Measure Bool, μ = (2⁻¹ : ENNReal) • (Measure.dirac true + Measure.dirac false) := ⟨_, rfl⟩
  haveI : IsProbabilityMeasure μ := ⟨by
    rw [hμ, Measure.smul_apply, Measure.add_apply, measure_univ, measure_univ, smul_eq_mul]
    rw [one_add_one_eq_two]; exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩
  have huniv : ({false, true} : Set Bool) = Set.univ := by ext b; cases b <;> simp
  have hμ1 : μ {false, true} = 1 := by rw [huniv]; exact measure_univ
  obtain ⟨X, hXd⟩ : ∃ X : ℕ → Bool → ℝ,
      X = fun i ω => if i = 0 then -3 else (if ω then 1/2 else 0) := ⟨_, rfl⟩
  have hX : ∀ i, Measurable (X i) := fun i => OMA.X_mo_109384.bool_meas _
  obtain ⟨label, hLd⟩ : ∃ label : ℕ → Bool → Bool, label = fun i _ => decide (i = 0) := ⟨_, rfl⟩
  have hLabel : ∀ i, Measurable (label i) := fun i => measurable_of_countable _
  obtain ⟨lawA, hAd⟩ : ∃ ν : Measure ℝ, ν = μ.map (X 0) := ⟨_, rfl⟩
  obtain ⟨lawB, hBd⟩ : ∃ ν : Measure ℝ, ν = μ.map (X 1) := ⟨_, rfl⟩
  haveI : IsProbabilityMeasure lawA := by rw [hAd]; exact Measure.isProbabilityMeasure_map (hX 0).aemeasurable
  haveI : IsProbabilityMeasure lawB := by rw [hBd]; exact Measure.isProbabilityMeasure_map (hX 1).aemeasurable
  have hX1 : X 1 ⁻¹' {1/2} = {true} := by
    ext ω; cases ω <;> simp [hXd]
  have hX2 : X 2 ⁻¹' {1/2} = {true} := by
    ext ω; cases ω <;> simp [hXd]
  have hμt : μ {true} = 2⁻¹ := by
    rw [hμ, Measure.smul_apply, Measure.add_apply, Measure.dirac_apply' _ (measurableSet_singleton _),
      Measure.dirac_apply' _ (measurableSet_singleton _)]
    simp
  have hBounded : ∀ i ω, |X i ω| ≤ 3 := by
    intro i ω; rw [hXd]; dsimp only; split_ifs <;> norm_num
  have hDep : ¬ iIndepFun X μ := by
    intro hi
    have h12 := hi.indepFun (show (1:ℕ) ≠ 2 by decide)
    have e := h12.measure_inter_preimage_eq_mul {1/2} {1/2} (measurableSet_singleton _)
      (measurableSet_singleton _)
    rw [hX1, hX2, Set.inter_self, hμt] at e
    have e2 := congrArg ENNReal.toReal e
    rw [ENNReal.toReal_mul, ENNReal.toReal_inv] at e2
    norm_num at e2
  have hAB : μ.map (X 0) ≠ μ.map (X 1) := by
    intro e
    have e1 : μ.map (X 0) {-3} = μ.map (X 1) {-3} := by rw [e]
    rw [Measure.map_apply (hX 0) (measurableSet_singleton _),
      Measure.map_apply (hX 1) (measurableSet_singleton _)] at e1
    have p0 : X 0 ⁻¹' {-3} = Set.univ := by ext ω; simp [hXd]
    have p1 : X 1 ⁻¹' {-3} = ∅ := by ext ω; cases ω <;> simp [hXd] <;> norm_num
    rw [p0, p1, measure_univ, measure_empty] at e1
    exact one_ne_zero e1
  have hT : IsStoppingTime (OMA.S_mo_109384.past X hX) (fun _ => ((1 : ℕ) : WithTop ℕ)) :=
    isStoppingTime_const _ _
  have hIT : Integrable (fun _ : Bool => ((1 : ℕ) : ℝ)) μ := integrable_const _
  have hF : OMA.S_mo_109384.survivalIndependentOfFuture μ X (fun _ => 1) := by
    intro j s hs
    dsimp only
    by_cases hj : j ≤ 1
    · simp [hj]; rw [hμ1, one_mul, huniv, Set.univ_inter]
    · simp [hj]
  have hLA : OMA.S_mo_109384.classLaw μ X label true lawA := by
    intro i s hs
    rw [hAd, Measure.map_apply (hX 0) hs]
    by_cases hi : i = 0
    · subst hi; simp [hLd]; rw [hμ1, one_mul]; rfl
    · simp [hLd, hi]
  have hLB : OMA.S_mo_109384.classLaw μ X label false lawB := by
    intro i s hs
    rw [hBd, Measure.map_apply (hX 1) hs]
    by_cases hi : i = 0
    · subst hi; simp [hLd]
    · have : X i = X 1 := by funext ω; simp [hXd, hi]
      simp [hLd, hi, this]; rw [hμ1, one_mul]; rfl
  have hIA : Integrable (fun x : ℝ => x) lawA := by
    rw [hAd]; show Integrable id _; rw [integrable_map_measure aestronglyMeasurable_id (hX 0).aemeasurable]
    exact Integrable.of_finite
  have hIB : Integrable (fun x : ℝ => x) lawB := by
    rw [hBd]; show Integrable id _; rw [integrable_map_measure aestronglyMeasurable_id (hX 1).aemeasurable]
    exact Integrable.of_finite
  have hMA : (∫ x : ℝ, x ∂lawA) = -3 := by
    rw [hAd]; show ∫ x, id x ∂(μ.map (X 0)) = _; rw [integral_map (hX 0).aemeasurable aestronglyMeasurable_id]
    simp [hXd, Measure.real, hμ1]
  have hMB : (∫ x : ℝ, x ∂lawB) < 1 := by
    rw [hBd]; show ∫ x, id x ∂(μ.map (X 1)) < _; rw [integral_map (hX 1).aemeasurable aestronglyMeasurable_id]
    have : (∫ ω, X 1 ω ∂μ) ≤ ∫ _ω, (1/2 : ℝ) ∂μ :=
      integral_mono Integrable.of_finite (integrable_const _) (fun ω => by
        cases ω <;> simp [hXd])
    simp only [integral_const, Measure.real, hμ1, smul_eq_mul] at this
    simp only [id]
    norm_num at this
    rw [hμ1, ENNReal.toReal_one] at this
    linarith
  have hBal : ∀ᵐ ω ∂μ, OMA.S_mo_109384.labeledCount label (fun _ => 1) false ω ≤
      OMA.S_mo_109384.labeledCount label (fun _ => 1) true ω :=
    ae_of_all _ (fun ω => by simp [OMA.S_mo_109384.labeledCount, hLd, Finset.filter_singleton])
  have key := (h μ X label (fun _ => 1) lawA lawB 3 hX hLabel hBounded hDep ⟨0, 1, hAB⟩ hT hIT hF
    (by rw [hAd, hBd]; exact hAB) hLA hLB hIA hIB (by rw [hMA]; norm_num) hMB hBal).2
  have s1 : (∫ ω, OMA.S_mo_109384.stoppedSum X (fun _ => 1) ω ∂μ) = -3 := by
    simp [OMA.S_mo_109384.stoppedSum, hXd, Measure.real, hμ1]
  have s2 : (∫ ω, (OMA.S_mo_109384.labeledCount label (fun _ => 1) true ω : ℝ) ∂μ) = 1 := by
    simp [OMA.S_mo_109384.labeledCount, hLd, Measure.real, hμ1]
  have s3 : (∫ ω, (OMA.S_mo_109384.labeledCount label (fun _ => 1) false ω : ℝ) ∂μ) = 0 := by
    simp [OMA.S_mo_109384.labeledCount, hLd]
  rw [s1, s2, s3, hMA] at key
  norm_num at key
