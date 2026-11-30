import OMAStatements.S_arxiv_2104_09401

open MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_arxiv_2104_09401.main := by
  intro κ F G _ _ a b
  funext i
  let μ := F i
  let ν := G i
  let ai := a i
  let bi := b i
  let S : Set (ℝ × ℝ) := {z : ℝ × ℝ | ai < z.1 ∧ z.1 < z.2 ∧ z.2 ≤ bi}
  have hS : MeasurableSet S :=
    (measurableSet_lt (measurable_const (a := ai)) measurable_fst).inter
      ((measurableSet_lt measurable_fst measurable_snd).inter
        (measurableSet_le measurable_snd (measurable_const (a := bi))))
  have hfiber : ∀ x : ℝ, Prod.mk x ⁻¹' S = if x ∈ Ioc ai bi then Ioc x bi else ∅ := by
    intro x
    ext y
    by_cases hx : x ∈ Ioc ai bi
    · simp only [hx, ↓reduceIte, mem_preimage, S, mem_ofPred_eq, mem_Ioc]
      exact ⟨fun h => ⟨h.2.1, h.2.2⟩, fun h => ⟨hx.1, h.1, h.2⟩⟩
    · simp only [hx, ↓reduceIte, mem_preimage, S, mem_ofPred_eq, mem_empty_iff_false, iff_false]
      rintro ⟨h1, h2, h3⟩
      exact hx ⟨h1, le_of_lt (lt_of_lt_of_le h2 h3)⟩
  have hdiff : ∀ x ∈ Ioc ai bi,
      ν (Ioc x bi) = ENNReal.ofReal (ν.real (Iic bi) - ν.real (Iic x)) := by
    intro x hx
    have hsub : Iic x ⊆ Iic bi := Iic_subset_Iic.mpr hx.2
    have hsdiff : Iic bi \ Iic x = Ioc x bi := by
      ext y; simp [mem_Ioc]
    have hreal : ν.real (Ioc x bi) = ν.real (Iic bi) - ν.real (Iic x) := by
      rw [← hsdiff, Measure.real, Measure.real, Measure.real,
        measure_diff hsub measurableSet_Iic.nullMeasurableSet (measure_ne_top ν _),
        ENNReal.toReal_sub_of_le (measure_mono hsub) (measure_ne_top ν _)]
    rw [← hreal, Measure.real, ENNReal.ofReal_toReal (measure_ne_top ν _)]
  have hprod : (μ.prod ν) S =
      ∫⁻ x in Ioc ai bi, ENNReal.ofReal (ν.real (Iic bi) - ν.real (Iic x)) ∂μ := by
    rw [Measure.prod_apply hS]
    have hcongr : ∀ x : ℝ,
        ν (Prod.mk x ⁻¹' S) =
          (Ioc ai bi).indicator (fun x => ENNReal.ofReal (ν.real (Iic bi) - ν.real (Iic x))) x := by
      intro x
      rw [hfiber x]
      by_cases hx : x ∈ Ioc ai bi
      · simp [hx, hdiff x hx]
      · simp [hx]
    simp_rw [hcongr]
    exact lintegral_indicator measurableSet_Ioc _
  have hnonneg : 0 ≤ᵐ[μ.restrict (Ioc ai bi)] fun x => ν.real (Iic bi) - ν.real (Iic x) := by
    refine (ae_restrict_mem measurableSet_Ioc).mono fun x hx => ?_
    exact sub_nonneg.mpr (measureReal_mono (Iic_subset_Iic.mpr hx.2))
  have hmono : Monotone (fun x : ℝ => ν.real (Iic x)) :=
    fun x y hxy => measureReal_mono (Iic_subset_Iic.mpr hxy)
  have hmeas : AEStronglyMeasurable (fun x : ℝ => ν.real (Iic bi) - ν.real (Iic x))
      (μ.restrict (Ioc ai bi)) :=
    (measurable_const.sub hmono.measurable).aestronglyMeasurable
  rw [integral_eq_lintegral_of_nonneg_ae hnonneg hmeas]
  change (∫⁻ x in Ioc ai bi, ENNReal.ofReal (ν.real (Iic bi) - ν.real (Iic x)) ∂μ).toReal =
    ((μ.prod ν) S).toReal
  rw [hprod]
