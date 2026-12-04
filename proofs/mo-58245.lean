import OMAStatements.S_mo_58245

namespace OMA.P_mo_58245

open OMA.S_mo_58245 Filter MeasureTheory ProbabilityTheory
open scoped Topology

private lemma binaryMeasure_real_true (p : unitInterval) :
    ((binaryMeasure p : Measure Bool).real {true}) = (p : ℝ) := by
  simp [binaryMeasure, bernoulliMeasure, Measure.real]

private lemma binaryMeasure_real_false (p : unitInterval) :
    ((binaryMeasure p : Measure Bool).real {false}) = 1 - (p : ℝ) := by
  have hunion : ({true} : Set Bool) ∪ {false} = Set.univ := by
    ext b; cases b <;> simp
  have hdisj : Disjoint ({true} : Set Bool) {false} := by simp
  have hadd := measureReal_union (μ := (binaryMeasure p : Measure Bool)) hdisj
    (MeasurableSet.singleton false)
  rw [hunion, binaryMeasure_real_true] at hadd
  have huniv : (binaryMeasure p : Measure Bool).real Set.univ = 1 := by
    rw [Measure.real, measure_univ, ENNReal.toReal_one]
  linarith

theorem solution : type_of% @OMA.S_mo_58245.main := by
  let τ : ∀ (X : Type) [MeasurableSpace X], TopologicalSpace (ProbabilityMeasure X) :=
    fun X _ => ⨅ (s : {s : Set X // MeasurableSet s}),
      TopologicalSpace.induced (fun μ => eventReading μ s.1) inferInstance
  have hcont_read : ∀ (X : Type) [MeasurableSpace X] (s : Set X), MeasurableSet s →
      @Continuous _ _ (τ X) inferInstance (fun μ => eventReading μ s) := by
    intro X _ s hs
    have hle : τ X ≤ TopologicalSpace.induced (fun μ => eventReading μ s) inferInstance :=
      iInf_le (fun t : {t : Set X // MeasurableSet t} =>
        TopologicalSpace.induced (fun μ => eventReading μ t.1) inferInstance) ⟨s, hs⟩
    exact (@continuous_def _ _ (τ X) inferInstance _).2 fun U hU =>
      hle _ (by
        have hopen : @IsOpen _ (TopologicalSpace.induced (fun μ => eventReading μ s) inferInstance)
            ((fun μ => eventReading μ s) ⁻¹' U) := ⟨U, hU, rfl⟩
        exact hopen)
  refine ⟨τ, hcont_read, ?_, ?_⟩
  · intro a ha0 ha1
    change Filter.Tendsto binaryMeasure (𝓝 a) (@nhds _ (τ Bool) (binaryMeasure a))
    rw [show @nhds _ (τ Bool) (binaryMeasure a) =
      ⨅ (s : {s : Set Bool // MeasurableSet s}),
        @nhds _ (TopologicalSpace.induced (fun μ => eventReading μ s.1) inferInstance) (binaryMeasure a)
      from @nhds_iInf _ _ (fun s : {s : Set Bool // MeasurableSet s} =>
        TopologicalSpace.induced (fun μ => eventReading μ s.1) inferInstance) (binaryMeasure a)]
    rw [Filter.tendsto_iInf]
    rintro ⟨s, _⟩
    rw [@nhds_induced _ _ inferInstance (fun μ => eventReading μ s) (binaryMeasure a),
      Filter.tendsto_comap_iff]
    change ContinuousAt (fun p : unitInterval => eventReading (binaryMeasure p) s) a
    have hcase : s = ∅ ∨ s = {true} ∨ s = {false} ∨ s = Set.univ := by
      by_cases ht : true ∈ s <;> by_cases hf : false ∈ s
      · right; right; right; ext b; cases b <;> simp [ht, hf]
      · right; left; ext b; cases b <;> simp [ht, hf]
      · right; right; left; ext b; cases b <;> simp [ht, hf]
      · left; ext b; cases b <;> simp [ht, hf]
    rcases hcase with rfl | rfl | rfl | rfl
    · simp only [eventReading, measureReal_empty]
      exact continuousAt_const
    · have hreal : ContinuousAt (fun p : unitInterval => ((binaryMeasure p : Measure Bool).real {true})) a := by
        simp only [binaryMeasure_real_true]
        exact continuous_subtype_val.continuousAt
      have hbool : ContinuousAt (fun p : unitInterval =>
          @decide (((binaryMeasure p : Measure Bool).real {true}) = 0) (Classical.propDecidable _)) a := by
        have hev : (fun p : unitInterval =>
            @decide (((binaryMeasure p : Measure Bool).real {true}) = 0) (Classical.propDecidable _)) =ᶠ[𝓝 a]
            fun _ => false := by
          have hopen : IsOpen {p : unitInterval | 0 < (p : ℝ)} :=
            isOpen_lt continuous_const continuous_subtype_val
          filter_upwards [hopen.mem_nhds ha0] with p hp
          simp only [binaryMeasure_real_true, decide_eq_false_iff_not]
          exact ne_of_gt hp
        exact continuousAt_const.congr hev.symm
      exact hreal.prodMk hbool
    · have hreal : ContinuousAt (fun p : unitInterval => ((binaryMeasure p : Measure Bool).real {false})) a := by
        simp only [binaryMeasure_real_false]
        exact (continuous_const.sub continuous_subtype_val).continuousAt
      have hbool : ContinuousAt (fun p : unitInterval =>
          @decide (((binaryMeasure p : Measure Bool).real {false}) = 0) (Classical.propDecidable _)) a := by
        have hev : (fun p : unitInterval =>
            @decide (((binaryMeasure p : Measure Bool).real {false}) = 0) (Classical.propDecidable _)) =ᶠ[𝓝 a]
            fun _ => false := by
          have hopen : IsOpen {p : unitInterval | (p : ℝ) < 1} :=
            isOpen_lt continuous_subtype_val continuous_const
          filter_upwards [hopen.mem_nhds ha1] with p hp
          simp only [binaryMeasure_real_false, decide_eq_false_iff_not]
          linarith
        exact continuousAt_const.congr hev.symm
      exact hreal.prodMk hbool
    · simp only [eventReading, Measure.real, measure_univ, ENNReal.toReal_one]
      exact continuousAt_const
  · intro p _ hppos htend
    have hcont : @Continuous _ _ (τ Bool) inferInstance
        (fun μ => (eventReading μ {true}).2) :=
      continuous_snd.comp (hcont_read Bool {true} (MeasurableSet.singleton true))
    have htend' := (hcont.tendsto (binaryMeasure 0)).comp htend
    have heq : (fun n => (eventReading (binaryMeasure (p n)) {true}).2) = fun _ => false := by
      funext n
      simp only [eventReading, binaryMeasure_real_true, decide_eq_false_iff_not]
      exact ne_of_gt (hppos n)
    have hlim : (eventReading (binaryMeasure 0) {true}).2 = true := by
      dsimp only [eventReading]
      rw [binaryMeasure_real_true]
      simp
    rw [Function.comp_def, heq, hlim] at htend'
    have hft : false = true := tendsto_nhds_unique tendsto_const_nhds htend'
    exact Bool.false_ne_true hft

end OMA.P_mo_58245

theorem OMA.solution : type_of% @OMA.S_mo_58245.main :=
  OMA.P_mo_58245.solution
