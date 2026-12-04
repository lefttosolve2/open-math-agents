import OMAStatements.S_mo_58245
import Mathlib

namespace OMA.P_mo_58245

open Filter MeasureTheory ProbabilityTheory OMA.S_mo_58245
open scoped Topology

/-- The coarsest topology making every event reading continuous. -/
noncomputable abbrev tauDef (X : Type) [MeasurableSpace X] :
    TopologicalSpace (ProbabilityMeasure X) :=
  ⨅ s : {s : Set X // MeasurableSet s},
    TopologicalSpace.induced (fun μ : ProbabilityMeasure X => eventReading μ s.1) inferInstance

lemma coe_binary (p : unitInterval) :
    ((binaryMeasure p : ProbabilityMeasure Bool) : Measure Bool) =
      bernoulliMeasure true false p := rfl

lemma reading_eq {X : Type} [MeasurableSpace X] (μ : ProbabilityMeasure X) (s : Set X) :
    eventReading μ s = ((μ : Measure X).real s, decide ((μ : Measure X).real s = 0)) := by
  unfold eventReading
  congr

lemma cont_reading (X : Type) [MeasurableSpace X] (s : Set X) (hs : MeasurableSet s) :
    @Continuous _ _ (tauDef X) inferInstance
      (fun μ : ProbabilityMeasure X => eventReading μ s) := by
  unfold tauDef
  exact continuous_iInf_dom (i := ⟨s, hs⟩) continuous_induced_dom

lemma tendsto_reading (a : unitInterval) (ha0 : 0 < (a : ℝ)) (ha1 : (a : ℝ) < 1)
    (s : Set Bool) :
    Tendsto (fun p => eventReading (binaryMeasure p) s) (𝓝 a)
      (𝓝 (eventReading (binaryMeasure a) s)) := by
  have hs : MeasurableSet s := MeasurableSet.of_discrete
  have hpos : ∀ᶠ p : unitInterval in 𝓝 a, 0 < (p : ℝ) :=
    (isOpen_lt continuous_const continuous_subtype_val).mem_nhds ha0
  have hlt : ∀ᶠ p : unitInterval in 𝓝 a, (p : ℝ) < 1 :=
    (isOpen_lt continuous_subtype_val continuous_const).mem_nhds ha1
  simp only [reading_eq, coe_binary]
  by_cases ht : true ∈ s <;> by_cases hf : false ∈ s
  · simp only [bernoulliMeasure_real_apply_of_mem_of_mem _ hs ht hf]
    exact tendsto_const_nhds
  · simp only [bernoulliMeasure_real_apply_of_mem_of_notMem _ hs ht hf]
    refine Filter.Tendsto.prodMk_nhds (continuous_subtype_val.tendsto a) ?_
    refine tendsto_nhds_of_eventually_eq ?_
    filter_upwards [hpos] with p hp
    simp [hp.ne', ha0.ne']
  · simp only [bernoulliMeasure_real_apply_of_notMem_of_mem _ hs ht hf]
    refine Filter.Tendsto.prodMk_nhds
      ((continuous_const.sub continuous_subtype_val).tendsto a) ?_
    refine tendsto_nhds_of_eventually_eq ?_
    filter_upwards [hlt] with p hp
    have h1 : (1 : ℝ) - (p : ℝ) ≠ 0 := by linarith
    have h2 : (1 : ℝ) - (a : ℝ) ≠ 0 := by linarith
    simp [h1, h2]
  · simp only [bernoulliMeasure_real_apply_of_notMem_of_notMem _ hs ht hf]
    exact tendsto_const_nhds

lemma contAt (a : unitInterval) (ha0 : 0 < (a : ℝ)) (ha1 : (a : ℝ) < 1) :
    @ContinuousAt _ _ inferInstance (tauDef Bool) binaryMeasure a := by
  unfold ContinuousAt tauDef
  rw [nhds_iInf]
  refine tendsto_iInf.2 fun s => ?_
  rw [@nhds_induced _ _ _ (fun μ : ProbabilityMeasure Bool => eventReading μ s.1)
    (binaryMeasure a)]
  exact tendsto_comap_iff.2 (tendsto_reading a ha0 ha1 s.1)

lemma not_tendsto (p : ℕ → unitInterval) (hpos : ∀ n, 0 < (p n : ℝ)) :
    ¬ Tendsto (fun n => binaryMeasure (p n)) atTop
      (@nhds _ (tauDef Bool) (binaryMeasure 0)) := by
  intro h
  have hs : MeasurableSet ({true} : Set Bool) := MeasurableSet.of_discrete
  have hc := cont_reading Bool {true} hs
  have h1 : Tendsto (fun n => eventReading (binaryMeasure (p n)) {true}) atTop
      (𝓝 (eventReading (binaryMeasure 0) {true})) :=
    (@Continuous.tendsto _ _ (tauDef Bool) _ _ hc (binaryMeasure 0)).comp h
  have h2 : Tendsto (fun n => (eventReading (binaryMeasure (p n)) {true}).2) atTop
      (𝓝 (eventReading (binaryMeasure 0) {true}).2) :=
    (continuous_snd.tendsto _).comp h1
  have e1 : ∀ n, (eventReading (binaryMeasure (p n)) {true}).2 = false := by
    intro n
    rw [reading_eq, coe_binary,
      bernoulliMeasure_real_apply_of_mem_of_notMem _ hs (by simp) (by simp)]
    simp [(hpos n).ne']
  have e2 : (eventReading (binaryMeasure 0) {true}).2 = true := by
    rw [reading_eq, coe_binary,
      bernoulliMeasure_real_apply_of_mem_of_notMem _ hs (by simp) (by simp)]
    simp
  simp only [e1, e2] at h2
  exact Bool.false_ne_true (tendsto_const_nhds_iff.1 h2)

end OMA.P_mo_58245

theorem OMA.solution : type_of% @OMA.S_mo_58245.main := by
  refine ⟨fun X _ => OMA.P_mo_58245.tauDef X, ?_, ?_, ?_⟩
  · intro X _ s hs
    exact OMA.P_mo_58245.cont_reading X s hs
  · intro a ha0 ha1
    exact OMA.P_mo_58245.contAt a ha0 ha1
  · intro p _ hpos
    exact OMA.P_mo_58245.not_tendsto p hpos
