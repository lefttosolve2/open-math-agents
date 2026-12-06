import OMAStatements.S_mo_56853

open MeasureTheory ProbabilityTheory Set Filter
open scoped unitInterval Topology

theorem OMA.solution : type_of% @OMA.S_mo_56853.main := by
  intro n μ ν hμ hν _ _ γ _ hfst hsnd _ hac
  cases n with
  | zero =>
    refine ⟨id, measurable_id, ?_⟩
    rw [Measure.map_id, ← hfst, ← hsnd]
    exact congrArg (fun f => γ.map f) (funext fun p => Subsingleton.elim p.1 p.2)
  | succ n =>
    haveI : StandardBorelSpace (EuclideanSpace ℝ (Fin (n + 1))) := standardBorel_of_polish
    obtain ⟨e, he⟩ := exists_measurableEmbedding_real (EuclideanSpace ℝ (Fin (n + 1)))
    let ρ := μ.map e
    haveI : IsProbabilityMeasure ρ := Measure.isProbabilityMeasure_map he.measurable.aemeasurable
    haveI : NullSingletonClass ρ := by
      constructor
      intro x
      rw [show ρ = μ.map e from rfl, Measure.map_apply he.measurable (measurableSet_singleton x)]
      exact hac ((subsingleton_singleton.preimage he.injective).measure_zero volume)
    have hc : Continuous (cdf ρ) := by
      rw [continuous_iff_continuousAt]
      intro x
      have hm := (cdf ρ).mono
      rw [hm.continuousAt_iff_leftLim_eq_rightLim, (cdf ρ).rightLim_eq]
      have hs := (cdf ρ).measure_singleton x
      rw [measure_cdf, measure_singleton, eq_comm, ENNReal.ofReal_eq_zero] at hs
      have hle := hm.leftLim_le (le_refl x)
      linarith
    let F (x : ℝ) : I := ⟨cdf ρ x, cdf_nonneg ρ x, cdf_le_one ρ x⟩
    have hF : Measurable F := hc.measurable.subtype_mk
    have attains {r : ℝ} (hr : 0 < r) (hr' : r < 1) : ∃ x, cdf ρ x = r := by
      obtain ⟨a, ha⟩ := ((tendsto_cdf_atBot ρ).eventually_lt_const hr).exists
      obtain ⟨b, hb⟩ := ((tendsto_cdf_atTop ρ).eventually_const_lt hr').exists
      have hab : a ≤ b := by
        by_contra! h
        linarith [monotone_cdf ρ h.le]
      obtain ⟨x, _, hx⟩ := intermediate_value_Icc hab hc.continuousOn
        (show r ∈ Icc (cdf ρ a) (cdf ρ b) from ⟨ha.le, hb.le⟩)
      exact ⟨x, hx⟩
    have uniform : ρ.map F = volume := by
      haveI : IsProbabilityMeasure (ρ.map F) := Measure.isProbabilityMeasure_map hF.aemeasurable
      apply Measure.ext_of_Iic
      intro t
      by_cases ht : t = ⊤
      · simp [ht]
      have ht' : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 (fun h => ht (Subtype.ext h))
      rw [Measure.map_apply hF measurableSet_Iic, unitInterval.volume_Iic,
        ← ofReal_measureReal (measure_ne_top ρ _)]
      congr 1
      let E := {x | cdf ρ x ≤ t}
      change ρ.real E = t
      apply le_antisymm
      · by_contra! h
        let r := ((t : ℝ) + ρ.real E) / 2
        have htr : (t : ℝ) < r := by dsimp [r]; linarith
        have hrE : r < ρ.real E := by dsimp [r]; linarith
        obtain ⟨b, hb⟩ := attains (t.2.1.trans_lt htr) (hrE.trans_le measureReal_le_one)
        have hsub : E ⊆ Iic b := by
          intro x hx
          change cdf ρ x ≤ t at hx
          change x ≤ b
          by_contra! hbx
          exact htr.not_ge (hb ▸ (monotone_cdf ρ hbx.le).trans hx)
        have hmass := measureReal_mono (μ := ρ) hsub
        rw [← cdf_eq_real, hb] at hmass
        exact hrE.not_ge hmass
      · rcases t.2.1.eq_or_lt with h | h
        · rw [← h]
          exact measureReal_nonneg
        obtain ⟨a, ha⟩ := attains h ht'
        have hsub : Iic a ⊆ E := fun x hx => (monotone_cdf ρ hx).trans_eq ha
        have hmass := measureReal_mono (μ := ρ) hsub
        rwa [← cdf_eq_real, ha] at hmass
    -- Kallenberg, Foundations of Modern Probability, Lemma 4.22, represents ν on the unit interval.
    obtain ⟨g, hg, hgν⟩ := ν.exists_measurable_map_eq
    refine ⟨g ∘ F ∘ e, hg.comp (hF.comp he.measurable), ?_⟩
    rw [← Measure.map_map hg (hF.comp he.measurable), ← Measure.map_map hF he.measurable]
    change (ρ.map F).map g = ν
    rw [uniform, hgν]
