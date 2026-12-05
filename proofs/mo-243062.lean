import OMAStatements.S_mo_243062
import Mathlib

/-!
The transition law is the image of a probability measure under the measurable coercion, so it is a
probability measure and its values are computed by `Measure.map_apply`. The conditional transition
probabilities come from the quenched rule applied to a singleton, after cancelling the finite,
nonzero mass of the history. The annealed law is `Measure.snd_compProd`, and its values follow from
`Measure.bind_apply`.
-/

open MeasureTheory ProbabilityTheory in
theorem OMA.solution : type_of% @OMA.S_mo_243062.main := by
  intro V _ _ E P _ Q _ hQ
  have h1 : ∀ (ω : OMA.S_mo_243062.Environment V E) (v : V),
      IsProbabilityMeasure (OMA.S_mo_243062.transition ω v) ∧
      ∀ B, MeasurableSet B → OMA.S_mo_243062.transition ω v B =
        (ω v : Measure {k : V // E v k}) {k | (k : V) ∈ B} := by
    intro ω v
    refine ⟨Measure.isProbabilityMeasure_map measurable_subtype_coe.aemeasurable, fun B hB => ?_⟩
    exact Measure.map_apply measurable_subtype_coe hB
  have h5 : Measure.map Prod.snd (P.compProd Q) = P.bind (fun ω => Q ω) :=
    Measure.snd_compProd P Q
  refine ⟨h1, fun n => measurable_pi_apply n, fun n => (measurable_pi_apply n).comp measurable_snd,
    ?_, h5, ?_⟩
  · intro ω n h k h0
    have hq := hQ ω n h {k} (measurableSet_singleton k)
    have e : {x : ℕ → V | x (n + 1) = k} = {x | x (n + 1) ∈ ({k} : Set V)} := rfl
    rw [e, hq, mul_comm, ENNReal.mul_div_cancel_right h0 (measure_ne_top _ _),
      (h1 ω (h n)).2 {k} (measurableSet_singleton k)]
    rfl
  · intro A hA
    rw [h5]
    exact Measure.bind_apply hA Q.measurable.aemeasurable
