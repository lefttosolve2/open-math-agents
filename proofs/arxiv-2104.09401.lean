import OMAStatements.S_arxiv_2104_09401

open MeasureTheory Set OMA.S_arxiv_2104_09401

theorem OMA.solution : type_of% @OMA.S_arxiv_2104_09401.main := by
  intro κ F G _ _ a b
  funext i
  let S : Set (ℝ × ℝ) := {z : ℝ × ℝ | a i < z.1 ∧ z.1 < z.2 ∧ z.2 ≤ b i}
  have hS_meas : MeasurableSet S := by
    have h1 : MeasurableSet {z : ℝ × ℝ | a i < z.1} :=
      measurableSet_lt measurable_const measurable_fst
    have h2 : MeasurableSet {z : ℝ × ℝ | z.1 < z.2} :=
      measurableSet_lt measurable_fst measurable_snd
    have h3 : MeasurableSet {z : ℝ × ℝ | z.2 ≤ b i} :=
      measurableSet_le measurable_snd measurable_const
    exact h1.inter (h2.inter h3)
  have hprod : ((F i).prod (G i)).real S =
      ∫ x, (G i).real (Prod.mk x ⁻¹' S) ∂(F i) := by
    unfold Measure.real
    rw [Measure.prod_apply hS_meas]
    have hfin : ∀ x, G i (Prod.mk x ⁻¹' S) ≠ ⊤ := fun x => measure_ne_top (G i) _
    have hint : Integrable (fun x => (G i (Prod.mk x ⁻¹' S)).toReal) (F i) := by
      refine Integrable.of_bound ?_ 1 (Filter.Eventually.of_forall fun x => ?_)
      · exact (Measurable.ennreal_toReal (measurable_measure_prodMk_left hS_meas)).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
        have hle : G i (Prod.mk x ⁻¹' S) ≤ 1 := by
          calc G i (Prod.mk x ⁻¹' S) ≤ G i Set.univ := measure_mono (Set.subset_univ _)
            _ = 1 := measure_univ
        exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hle)
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ => ENNReal.toReal_nonneg)
      hint.aestronglyMeasurable]
    congr 1
    refine lintegral_congr fun x => ?_
    exact (ENNReal.ofReal_toReal (hfin x)).symm
  rw [hprod]
  have hind : (fun x => (G i).real (Prod.mk x ⁻¹' S)) =
      (Ioc (a i) (b i)).indicator (fun x => (G i).real (Iic (b i)) - (G i).real (Iic x)) := by
    ext x
    by_cases hx : x ∈ Ioc (a i) (b i)
    · rw [Set.indicator_of_mem hx]
      have hsec : Prod.mk x ⁻¹' S = Ioc x (b i) := by
        ext y
        simp only [Set.mem_preimage, S, Set.mem_setOf_eq, Set.mem_Ioc]
        exact ⟨fun h => ⟨h.2.1, h.2.2⟩, fun h => ⟨hx.1, h.1, h.2⟩⟩
      rw [hsec]
      have hunion : Iic x ∪ Ioc x (b i) = Iic (b i) := Iic_union_Ioc_eq_Iic hx.2
      have hdisj : Disjoint (Iic x) (Ioc x (b i)) := Iic_disjoint_Ioc le_rfl
      have hadd := measureReal_union (μ := G i) hdisj measurableSet_Ioc
        (measure_ne_top (G i) _) (measure_ne_top (G i) _)
      rw [hunion] at hadd
      linarith
    · rw [Set.indicator_of_notMem hx]
      have hemp : Prod.mk x ⁻¹' S = ∅ := by
        ext y
        simp only [Set.mem_preimage, S, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨h1, h2, h3⟩
        exact hx ⟨h1, le_of_lt (lt_of_lt_of_le h2 h3)⟩
      rw [hemp, measureReal_empty]
  rw [hind, integral_indicator measurableSet_Ioc]
