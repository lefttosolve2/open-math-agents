import OMAStatements.S_mo_243062
import Mathlib

open MeasureTheory ProbabilityTheory OMA.S_mo_243062 in
theorem OMA.solution : type_of% @OMA.S_mo_243062.main := by
  intro V _ _ E P _ Q _ hQ
  have ha : ∀ (ω : Environment V E) (v : V) (B : Set V), MeasurableSet B →
      transition ω v B = (ω v : Measure {k : V // E v k}) {k | (k : V) ∈ B} := by
    intro ω v B hB
    unfold transition
    rw [Measure.map_apply measurable_subtype_coe hB]
    rfl
  have he : Measure.map Prod.snd (P.compProd Q) = P.bind (fun ω => Q ω) :=
    Measure.snd_compProd P Q
  refine ⟨fun ω v => ⟨?_, ha ω v⟩, fun n => measurable_pi_apply n,
    fun n => (measurable_pi_apply n).comp measurable_snd, ?_, he, ?_⟩
  · unfold transition
    exact Measure.isProbabilityMeasure_map measurable_subtype_coe.aemeasurable
  · intro ω n h k hne
    have h1 := hQ ω n h {k} (measurableSet_singleton k)
    have h2 : {x : ℕ → V | x (n + 1) ∈ ({k} : Set V)} = {x | x (n + 1) = k} := rfl
    rw [h2] at h1
    rw [h1, ha ω (h n) {k} (measurableSet_singleton k)]
    rw [mul_comm, mul_div_assoc, ENNReal.div_self hne (measure_ne_top _ _), mul_one]
    rfl
  · intro A hA
    rw [he, Measure.bind_apply hA Q.measurable.aemeasurable]
