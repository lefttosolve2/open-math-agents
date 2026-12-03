import OMAStatements.S_mo_58245

open Set Filter Topology MeasureTheory ProbabilityTheory OMA.S_mo_58245

namespace OMA.X_mo_58245

private theorem mass (s : Set Bool) (p : unitInterval) [DecidablePred (· ∈ s)] :
    (binaryMeasure p : Measure Bool).real s =
      if true ∈ s then (if false ∈ s then 1 else (p : ℝ))
      else (if false ∈ s then 1-(p : ℝ) else 0) := by
  classical
  have hs : MeasurableSet s := MeasurableSet.of_discrete
  change (bernoulliMeasure true false p).real s = _
  by_cases ht : true ∈ s <;> by_cases hf : false ∈ s <;> simp [ht,hf,hs]

private theorem reading (s : Set Bool) (a : unitInterval) (ha : 0 < (a : ℝ))
    (ha' : (a : ℝ) < 1) : ContinuousAt (fun p => eventReading (binaryMeasure p) s) a := by
  classical
  have hc (f : unitInterval → ℝ) (hf : Continuous f) (hp : 0 < f a) :
      ContinuousAt (fun p => (f p,decide (f p = 0))) a := by
    have hne : ∀ᶠ p in 𝓝 a, 0 < f p := hf.continuousAt (lt_mem_nhds hp)
    have hb : Tendsto (fun p => decide (f p = 0)) (𝓝 a) (𝓝 false) :=
      tendsto_nhds_of_eventually_eq (hne.mono (fun p hp => by simp [hp.ne']))
    have hba : decide (f a = 0) = false := by simp [hp.ne']
    change Tendsto _ _ (𝓝 (f a, decide (f a = 0)))
    rw [hba]
    exact hf.continuousAt.prodMk_nhds hb
  unfold eventReading
  simp_rw [mass]
  by_cases ht : true ∈ s <;> by_cases hf : false ∈ s <;> simp only [ht,hf,if_pos,if_neg]
  · exact continuousAt_const
  · exact hc Subtype.val continuous_subtype_val ha
  · exact hc (fun p => 1-(p : ℝ)) (continuous_const.sub continuous_subtype_val) (by linarith)
  · exact continuousAt_const

end OMA.X_mo_58245

open OMA.X_mo_58245 in
theorem OMA.solution : type_of% @OMA.S_mo_58245.main := by
  classical
  let read (X : Type) [MeasurableSpace X] (μ : ProbabilityMeasure X) : Set X → ℝ × Bool :=
    fun s => eventReading μ s
  let τ (X : Type) [MeasurableSpace X] := TopologicalSpace.induced (read X) inferInstance
  refine ⟨τ, ?_, ?_, ?_⟩
  · intro X _ s _
    letI : TopologicalSpace (ProbabilityMeasure X) := τ X
    have hc : Continuous (read X) := continuous_induced_dom
    exact ((continuous_apply s) : Continuous (fun f : Set X → ℝ × Bool => f s)).comp hc
  · intro a ha ha'
    letI : TopologicalSpace (ProbabilityMeasure Bool) := τ Bool
    have hI : IsInducing (read Bool) := ⟨rfl⟩
    exact hI.tendsto_nhds_iff.mpr (tendsto_pi_nhds.mpr fun s => reading s a ha ha')
  · intro p _ hp ht
    letI : TopologicalSpace (ProbabilityMeasure Bool) := τ Bool
    have hI : IsInducing (read Bool) := ⟨rfl⟩
    have hs := (tendsto_pi_nhds.mp (hI.tendsto_nhds_iff.mp ht)) ({true} : Set Bool)
    have hb : Tendsto (fun n => (eventReading (binaryMeasure (p n)) {true}).2)
        atTop (𝓝 (eventReading (binaryMeasure 0) {true}).2) :=
      continuous_snd.continuousAt.tendsto.comp hs
    have hn (n : ℕ) : (eventReading (binaryMeasure (p n)) {true}).2 = false := by
      unfold eventReading
      rw [mass]
      simp [(hp n).ne']
    have h0 : (eventReading (binaryMeasure 0) {true}).2 = true := by
      unfold eventReading
      rw [mass]
      simp
    simp only [hn,h0] at hb
    exact Bool.false_ne_true (tendsto_const_nhds_iff.mp hb)
