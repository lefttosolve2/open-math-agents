import OMAStatements.S_mo_345362
import Mathlib

open MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_345362.main := by
  intro d hd
  let E := Fin d → ℝ
  letI : MeasurableSpace C(E, E) := borel C(E, E)
  letI : BorelSpace C(E, E) := ⟨rfl⟩
  let ν : Measure ℝ := volume.restrict (Icc 0 1)
  haveI : IsProbabilityMeasure ν := ⟨by simp [ν, Real.volume_Icc]⟩
  let F : ℝ → C(E,E) := fun t ↦ ContinuousMap.const E (fun _ ↦ t)
  have hc : Continuous F := ContinuousMap.continuous_const'.comp (continuous_pi fun _ ↦ continuous_id)
  have hF : Function.Injective F := by
    intro s t h
    exact congrArg (fun f : C(E,E) ↦ f 0 ⟨0,hd⟩) h
  refine ⟨ν.map F, ν.isProbabilityMeasure_map hc.measurable.aemeasurable, ⟨?_⟩, ?_⟩
  · intro f
    rw [Measure.map_apply hc.measurable (measurableSet_singleton f)]
    have hsub : (F ⁻¹' {f}).Subsingleton := by
      intro a ha b hb
      exact hF (ha.trans hb.symm)
    exact hsub.measure_zero ν
  · intro g
    rw [Measure.map_map (ContinuousMap.continuous_precomp g).measurable hc.measurable]
    rfl
