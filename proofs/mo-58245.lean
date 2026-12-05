import OMAStatements.S_mo_58245
import Mathlib

/-!
# Relative convergence of probability measures

Proves `OMA.S_mo_58245.main` by equipping `ProbabilityMeasure X` with the topology
induced by all measurable event readings `μ ↦ ((μ : Measure X).real s, decide ((μ : Measure X).real s = 0))`.
- Measurable event readings are continuous directly as compositions with product projections.
- On `Bool`, every subset is constant (`∅`, `univ`) or gives mass `p` (`{true}`) or `1 - p` (`{false}`);
  for `0 < a < 1`, both `p` and `1 - p` stay strictly positive in a neighborhood of `a`,
  making the discrete zero-mass indicator locally constant (`false`).
- If `p n > 0` tends to `0`, the zero-mass indicator on `{true}` is constantly `false` along
  `p n` while taking the value `true` at `binaryMeasure 0`, preventing convergence.
-/

namespace OMA.S_mo_58245

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

private noncomputable abbrev relTop (X : Type) [MeasurableSpace X] :
    TopologicalSpace (ProbabilityMeasure X) :=
  TopologicalSpace.induced
    (fun (μ : ProbabilityMeasure X) (s : {s : Set X // MeasurableSet s}) => eventReading μ s.1)
    inferInstance

private lemma relTop_event_continuous (X : Type) [MeasurableSpace X] (s : Set X)
    (hs : MeasurableSet s) :
    @Continuous _ _ (relTop X) inferInstance (fun μ => eventReading μ s) := by
  let _inst : TopologicalSpace (ProbabilityMeasure X) := relTop X
  have h1 : Continuous (fun g : ({s : Set X // MeasurableSet s} → ℝ × Bool) => g ⟨s, hs⟩) :=
    continuous_apply (⟨s, hs⟩ : {s : Set X // MeasurableSet s})
  have h2 : Continuous (fun μ (s : {s : Set X // MeasurableSet s}) => eventReading μ s.1) :=
    continuous_induced_dom
  exact h1.comp h2

private lemma binaryMeasure_coe_real (x : unitInterval) (s : Set Bool) :
    (binaryMeasure x : Measure Bool).real s = (bernoulliMeasure true false x).real s :=
  rfl

private lemma relTop_binary_continuousAt (a : unitInterval) (ha0 : 0 < (a : ℝ)) (ha1 : (a : ℝ) < 1) :
    @ContinuousAt _ _ inferInstance (relTop Bool) binaryMeasure a := by
  change Tendsto binaryMeasure (𝓝 a) (@nhds _ (relTop Bool) (binaryMeasure a))
  rw [@nhds_induced _ _ inferInstance
    (fun (μ : ProbabilityMeasure Bool) (s : {s : Set Bool // MeasurableSet s}) => eventReading μ s.1)
    (binaryMeasure a)]
  rw [Filter.tendsto_comap_iff, tendsto_pi_nhds]
  rintro ⟨s, hs⟩
  change ContinuousAt (fun x : unitInterval => eventReading (binaryMeasure x) s) a
  by_cases ht : true ∈ s <;> by_cases hf : false ∈ s
  · have hconst : (fun x : unitInterval => eventReading (binaryMeasure x) s) =
        fun _ => (1, false) := by
      funext x
      have hm : (binaryMeasure x : Measure Bool).real s = 1 := by
        rw [binaryMeasure_coe_real]
        exact bernoulliMeasure_real_apply_of_mem_of_mem x hs ht hf
      simp [eventReading, hm]
    rw [hconst]
    exact continuousAt_const
  · have hfun : (fun x : unitInterval => eventReading (binaryMeasure x) s) =
        fun x : unitInterval => (Subtype.val x, decide (Subtype.val x = 0)) := by
      funext x
      have hm : (binaryMeasure x : Measure Bool).real s = (x : ℝ) := by
        rw [binaryMeasure_coe_real]
        exact bernoulliMeasure_real_apply_of_mem_of_notMem x hs ht hf
      simp [eventReading, hm]
    rw [hfun]
    have hcont : ContinuousAt (fun x : unitInterval => ((x : ℝ), false)) a :=
      continuous_subtype_val.continuousAt.prodMk continuousAt_const
    refine hcont.congr ?_
    filter_upwards [continuous_subtype_val.continuousAt (Ioi_mem_nhds ha0)] with x hx
    change 0 < (x : ℝ) at hx
    simp [hx.ne']
  · have hfun : (fun x : unitInterval => eventReading (binaryMeasure x) s) =
        fun x : unitInterval => (1 - Subtype.val x, decide (1 - Subtype.val x = 0)) := by
      funext x
      have hm : (binaryMeasure x : Measure Bool).real s = 1 - (x : ℝ) := by
        rw [binaryMeasure_coe_real]
        exact bernoulliMeasure_real_apply_of_notMem_of_mem x hs ht hf
      simp [eventReading, hm]
    rw [hfun]
    have hcont : ContinuousAt (fun x : unitInterval => (1 - (x : ℝ), false)) a :=
      (continuousAt_const.sub continuous_subtype_val.continuousAt).prodMk continuousAt_const
    refine hcont.congr ?_
    filter_upwards [continuous_subtype_val.continuousAt (Iio_mem_nhds ha1)] with x hx
    change (x : ℝ) < 1 at hx
    have hne : 1 - (x : ℝ) ≠ 0 := sub_ne_zero.2 hx.ne'
    simp [hne]
  · have hconst : (fun x : unitInterval => eventReading (binaryMeasure x) s) =
        fun _ => (0, true) := by
      funext x
      have hm : (binaryMeasure x : Measure Bool).real s = 0 := by
        rw [binaryMeasure_coe_real]
        exact bernoulliMeasure_real_apply_of_notMem_of_notMem x hs ht hf
      simp [eventReading, hm]
    rw [hconst]
    exact continuousAt_const

end OMA.S_mo_58245

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_58245.main := by
  refine ⟨fun X _ => OMA.S_mo_58245.relTop X, OMA.S_mo_58245.relTop_event_continuous,
    OMA.S_mo_58245.relTop_binary_continuousAt, ?_⟩
  intro p _ hppos hT
  have hcont : @Continuous _ _ (OMA.S_mo_58245.relTop Bool) inferInstance
      (fun μ => OMA.S_mo_58245.eventReading μ {true}) :=
    OMA.S_mo_58245.relTop_event_continuous Bool {true} (MeasurableSet.singleton true)
  have hca : Tendsto (fun μ => OMA.S_mo_58245.eventReading μ {true})
      (@nhds _ (OMA.S_mo_58245.relTop Bool) (OMA.S_mo_58245.binaryMeasure 0))
      (𝓝 (OMA.S_mo_58245.eventReading (OMA.S_mo_58245.binaryMeasure 0) {true})) :=
    @Continuous.continuousAt _ _ (OMA.S_mo_58245.relTop Bool) inferInstance _
      (OMA.S_mo_58245.binaryMeasure 0) hcont
  have htend : Tendsto (fun n => (OMA.S_mo_58245.eventReading (OMA.S_mo_58245.binaryMeasure (p n)) {true}).2)
      atTop (𝓝 (OMA.S_mo_58245.eventReading (OMA.S_mo_58245.binaryMeasure 0) {true}).2) :=
    continuous_snd.continuousAt.tendsto.comp (hca.comp hT)
  have hconst : (fun n => (OMA.S_mo_58245.eventReading (OMA.S_mo_58245.binaryMeasure (p n)) {true}).2) =
      fun _ => false := by
    funext n
    have hm : (OMA.S_mo_58245.binaryMeasure (p n) : Measure Bool).real {true} = (p n : ℝ) := by
      rw [OMA.S_mo_58245.binaryMeasure_coe_real]
      exact bernoulliMeasure_real_apply_of_mem_of_notMem (p n) (MeasurableSet.singleton true) rfl (by decide)
    simp [OMA.S_mo_58245.eventReading, hm, (hppos n).ne']
  have hlim : (OMA.S_mo_58245.eventReading (OMA.S_mo_58245.binaryMeasure 0) {true}).2 = true := by
    have hm : (OMA.S_mo_58245.binaryMeasure 0 : Measure Bool).real {true} = 0 := by
      rw [OMA.S_mo_58245.binaryMeasure_coe_real]
      exact bernoulliMeasure_real_apply_of_mem_of_notMem 0 (MeasurableSet.singleton true) rfl (by decide)
    simp [OMA.S_mo_58245.eventReading, hm]
  rw [hconst, hlim, tendsto_const_nhds_iff] at htend
  cases htend
