import OMAStatements.S_mo_273394

-- Problem: when is the average of a function with Gaussian inputs bounded away from zero
-- Upstream: formal-conjectures statements/mo-273394.lean:0 (declaration OMA.S_mo_273394.main)
-- Credit: @kub-inst (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open MeasureTheory ProbabilityTheory

private lemma gaussianReal_zero_one_measurePreserving_neg :
    MeasurePreserving (MeasurableEquiv.neg ℝ) (gaussianReal 0 1) (gaussianReal 0 1) := by
  refine ⟨(MeasurableEquiv.neg ℝ).measurable, ?_⟩
  change Measure.map (fun x : ℝ => -x) (gaussianReal 0 1) = gaussianReal 0 1
  rw [ProbabilityTheory.gaussianReal_map_neg]
  simp

private lemma gaussianReal_zero_one_singleton_zero :
    gaussianReal 0 1 ({0} : Set ℝ) = 0 := by
  have hac : gaussianReal 0 1 ≪ volume :=
    ProbabilityTheory.gaussianReal_absolutelyContinuous 0 (by norm_num)
  exact hac (Real.volume_singleton)

theorem OMA.solution : type_of% @OMA.S_mo_273394.main := by
  intro φ hφ β hβ hint
  set μ : Measure ℝ := gaussianReal 0 1
  have hmp : MeasurePreserving (MeasurableEquiv.neg ℝ) μ μ :=
    gaussianReal_zero_one_measurePreserving_neg
  have hneg_int : Integrable (fun x : ℝ => (-x) * φ (β * (-x))) μ :=
    (hmp.integrable_comp_emb (MeasurableEquiv.neg ℝ).measurableEmbedding
      (g := fun x : ℝ => x * φ (β * x))).mpr hint
  have hneg_eq : ∫ x, (-x) * φ (β * (-x)) ∂μ = ∫ x, x * φ (β * x) ∂μ := by
    have h1 := hmp.integral_comp' (g := fun x : ℝ => x * φ (β * x))
    simpa using h1
  let h : ℝ → ℝ := fun x => x * φ (β * x) + (-x) * φ (β * (-x))
  have hh_int : Integrable h μ := hint.add hneg_int
  have hh_pos : ∀ x : ℝ, x ≠ 0 → 0 < h x := by
    intro x hx
    dsimp only [h]
    rcases lt_or_gt_of_ne hx with hlt | hgt
    · have hpos : 0 < β * (-x) := mul_pos hβ (neg_pos.mpr hlt)
      have hltφ : φ (-(β * (-x))) < φ (β * (-x)) := hφ _ hpos
      have hltφ' : φ (β * x) < φ (β * (-x)) := by
        simpa [mul_neg, neg_neg] using hltφ
      nlinarith
    · have hpos : 0 < β * x := mul_pos hβ hgt
      have hltφ : φ (-(β * x)) < φ (β * x) := hφ _ hpos
      have hltφ' : φ (β * (-x)) < φ (β * x) := by
        simpa [mul_neg] using hltφ
      nlinarith
  have hh_nonneg : ∀ x : ℝ, 0 ≤ h x := by
    intro x
    by_cases hx : x = 0
    · simp [h, hx]
    · exact le_of_lt (hh_pos x hx)
  have hsupp : ({0} : Set ℝ)ᶜ ⊆ Function.support h := by
    intro x hx
    exact ne_of_gt (hh_pos x hx)
  have hmeas_pos : 0 < μ (Function.support h) := by
    have hcompl : μ ({0} : Set ℝ)ᶜ = 1 := by
      rw [measure_compl (measurableSet_singleton 0) (by simp [μ, gaussianReal_zero_one_singleton_zero])]
      simp [μ, gaussianReal_zero_one_singleton_zero]
    have hle : μ ({0} : Set ℝ)ᶜ ≤ μ (Function.support h) := measure_mono hsupp
    rw [hcompl] at hle
    exact lt_of_lt_of_le zero_lt_one hle
  have hh_int_pos : 0 < ∫ x, h x ∂μ := by
    rw [integral_pos_iff_support_of_nonneg hh_nonneg hh_int]
    exact hmeas_pos
  have hh_int_eq : ∫ x, h x ∂μ = (∫ x, x * φ (β * x) ∂μ) + (∫ x, (-x) * φ (β * (-x)) ∂μ) :=
    integral_add hint hneg_int
  linarith
