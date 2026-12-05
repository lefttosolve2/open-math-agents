import OMAStatements.S_mo_243062
import Mathlib

open MeasureTheory ProbabilityTheory in
theorem OMA.solution : type_of% @OMA.S_mo_243062.main := by
  intro V _ _ E P _ Q _ hQ
  have hmeas : ∀ v : V, Measurable (fun k : {k : V // E v k} => (k : V)) :=
    fun v => measurable_subtype_coe
  have htr : ∀ (ω : OMA.S_mo_243062.Environment V E) (v : V) (B : Set V), MeasurableSet B →
      OMA.S_mo_243062.transition ω v B =
        (ω v : Measure {k : V // E v k}) {k | (k : V) ∈ B} := by
    intro ω v B hB
    unfold OMA.S_mo_243062.transition
    rw [Measure.map_apply (hmeas v) hB]
    rfl
  have hsnd : Measure.map Prod.snd (P.compProd Q) = P.bind (fun ω => Q ω) :=
    Measure.snd_compProd P Q
  refine ⟨fun ω v => ⟨?_, htr ω v⟩, fun n => measurable_pi_apply n,
    fun n => (measurable_pi_apply n).comp measurable_snd, ?_, hsnd, ?_⟩
  · unfold OMA.S_mo_243062.transition
    exact Measure.isProbabilityMeasure_map (hmeas v).aemeasurable
  · intro ω n h k hne
    have h1 := hQ ω n h {k} (measurableSet_singleton k)
    have h2 := htr ω (h n) {k} (measurableSet_singleton k)
    simp only [Set.mem_singleton_iff] at h1 h2
    rw [h1, h2, mul_comm, ENNReal.mul_div_cancel_right hne (measure_ne_top _ _)]
  · intro A hA
    rw [hsnd, Measure.bind_apply hA Q.measurable.aemeasurable]
