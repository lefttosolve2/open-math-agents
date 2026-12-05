import OMAStatements.S_mo_58245
open OMA.S_mo_58245
open Filter MeasureTheory ProbabilityTheory
open scoped Topology
namespace OMAAux_S_mo_58245
open Filter MeasureTheory ProbabilityTheory
open scoped Topology
theorem main_aux : ∃ τ : ∀ (X : Type) [MeasurableSpace X], TopologicalSpace (ProbabilityMeasure X),
    (∀ (X : Type) [MeasurableSpace X] (s : Set X), MeasurableSet s →
      @Continuous _ _ (τ X) inferInstance (fun μ => eventReading μ s)) ∧
    (∀ a : unitInterval, 0 < (a : ℝ) → (a : ℝ) < 1 →
      @ContinuousAt _ _ inferInstance (τ Bool) binaryMeasure a) ∧
    ∀ p : ℕ → unitInterval, Tendsto p atTop (𝓝 0) → (∀ n, 0 < (p n : ℝ)) →
      ¬ Tendsto (fun n => binaryMeasure (p n)) atTop (@nhds _ (τ Bool) (binaryMeasure 0))  := by
  classical
  let τ : ∀ (X : Type) [MeasurableSpace X], TopologicalSpace (ProbabilityMeasure X) :=
    fun X _ => ⨅ s : {s : Set X // MeasurableSet s},
      TopologicalSpace.induced (fun μ => OMA.S_mo_58245.eventReading μ s.1) inferInstance
  have hval : ∀ (p : unitInterval) (s : Set Bool),
      (OMA.S_mo_58245.binaryMeasure p : Measure Bool).real s
        = (if true ∈ s then (p : ℝ) else 0) + (if false ∈ s then 1 - (p : ℝ) else 0) := by
    intro p s
    show (bernoulliMeasure true false p).real s = _
    rw [bernoulliMeasure_real_apply p (MeasurableSet.of_discrete)]
    by_cases h1 : true ∈ s <;> by_cases h2 : false ∈ s <;> simp [h1, h2]
  have hread : ∀ (p : unitInterval) (s : Set Bool),
      OMA.S_mo_58245.eventReading (OMA.S_mo_58245.binaryMeasure p) s
        = ((OMA.S_mo_58245.binaryMeasure p : Measure Bool).real s,
          decide ((OMA.S_mo_58245.binaryMeasure p : Measure Bool).real s = 0)) := fun p s => rfl
  refine ⟨τ, ?_, ?_, ?_⟩
  · intro X _ s hs
    exact continuous_iInf_dom (i := (⟨s, hs⟩ : {s : Set X // MeasurableSet s})) continuous_induced_dom
  · intro a ha0 ha1
    show Tendsto OMA.S_mo_58245.binaryMeasure (𝓝 a)
      (@nhds _ (τ Bool) (OMA.S_mo_58245.binaryMeasure a))
    have e : @nhds _ (τ Bool) (OMA.S_mo_58245.binaryMeasure a)
        = ⨅ s : {s : Set Bool // MeasurableSet s},
          Filter.comap (fun μ => OMA.S_mo_58245.eventReading μ s.1)
            (𝓝 (OMA.S_mo_58245.eventReading (OMA.S_mo_58245.binaryMeasure a) s.1)) := by
      refine nhds_iInf.trans (iInf_congr fun s => ?_)
      exact nhds_induced _ _
    rw [e, tendsto_iInf]
    rintro ⟨s, -⟩
    rw [tendsto_comap_iff]
    have hc : Continuous (fun p : unitInterval =>
        (OMA.S_mo_58245.binaryMeasure p : Measure Bool).real s) := by
      simp only [hval]
      refine Continuous.add ?_ ?_
      · split
        · exact continuous_subtype_val
        · exact continuous_const
      · split
        · exact continuous_const.sub continuous_subtype_val
        · exact continuous_const
    have hnear : ∀ᶠ p : unitInterval in 𝓝 a, 0 < (p : ℝ) ∧ (p : ℝ) < 1 :=
      (continuous_subtype_val.tendsto a).eventually (Ioo_mem_nhds ha0 ha1)
    have hz : ∀ p : unitInterval, 0 < (p : ℝ) → (p : ℝ) < 1 →
        ((OMA.S_mo_58245.binaryMeasure p : Measure Bool).real s = 0 ↔ true ∉ s ∧ false ∉ s) := by
      intro p h0 h1
      rw [hval]
      by_cases ht : true ∈ s <;> by_cases hf : false ∈ s <;> simp [ht, hf]
      · exact fun h => h0.ne' (by rw [h]; rfl)
      · intro h
        linarith
    have hd : ∀ᶠ p : unitInterval in 𝓝 a,
        decide ((OMA.S_mo_58245.binaryMeasure p : Measure Bool).real s = 0)
          = decide ((OMA.S_mo_58245.binaryMeasure a : Measure Bool).real s = 0) := by
      refine hnear.mono fun p hp => ?_
      exact decide_eq_decide.2 ((hz p hp.1 hp.2).trans (hz a ha0 ha1).symm)
    show Tendsto (fun p => OMA.S_mo_58245.eventReading (OMA.S_mo_58245.binaryMeasure p) s) (𝓝 a)
      (𝓝 (OMA.S_mo_58245.eventReading (OMA.S_mo_58245.binaryMeasure a) s))
    simp only [hread]
    refine (hc.tendsto a).prodMk_nhds ?_
    exact tendsto_const_nhds.congr' (hd.mono fun p hp => hp.symm)
  · intro p _ hp h
    have h1 : Tendsto (fun n => OMA.S_mo_58245.eventReading (OMA.S_mo_58245.binaryMeasure (p n)) {true})
        atTop (𝓝 (OMA.S_mo_58245.eventReading (OMA.S_mo_58245.binaryMeasure 0) {true})) := by
      have e : @nhds _ (τ Bool) (OMA.S_mo_58245.binaryMeasure 0)
          = ⨅ s : {s : Set Bool // MeasurableSet s},
            Filter.comap (fun μ => OMA.S_mo_58245.eventReading μ s.1)
              (𝓝 (OMA.S_mo_58245.eventReading (OMA.S_mo_58245.binaryMeasure 0) s.1)) := by
        refine nhds_iInf.trans (iInf_congr fun s => ?_)
        exact nhds_induced _ _
      rw [e, tendsto_iInf] at h
      exact tendsto_comap_iff.1 (h ⟨{true}, MeasurableSet.of_discrete⟩)
    have h2 := (continuous_snd.tendsto _).comp h1
    rw [nhds_discrete, tendsto_pure] at h2
    obtain ⟨n, hn⟩ := h2.exists
    have e1 : (OMA.S_mo_58245.binaryMeasure (p n) : Measure Bool).real {true} = (p n : ℝ) := by
      rw [hval]
      simp
    have e0 : (OMA.S_mo_58245.binaryMeasure 0 : Measure Bool).real {true} = 0 := by
      rw [hval]
      simp
    change decide ((OMA.S_mo_58245.binaryMeasure (p n) : Measure Bool).real {true} = 0)
      = decide ((OMA.S_mo_58245.binaryMeasure 0 : Measure Bool).real {true} = 0) at hn
    rw [e1, e0, decide_eq_decide] at hn
    exact (hp n).ne' (hn.2 rfl)
end OMAAux_S_mo_58245

theorem OMA.solution : type_of% @OMA.S_mo_58245.main := by exact @OMAAux_S_mo_58245.main_aux
