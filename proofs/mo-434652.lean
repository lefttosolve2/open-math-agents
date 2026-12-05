import OMAStatements.S_mo_434652
import Mathlib

open MeasureTheory ProbabilityTheory unitInterval

theorem OMA.solution : type_of% @OMA.S_mo_434652.main := by
  intro Y _ _ _ K _
  obtain ⟨g, hg, hmap⟩ := MeasureTheory.Measure.exists_measurable_map_eq
    ((K ∘ₖ Kernel.const Unit (volume : Measure I)) ())
  refine ⟨g, hg, fun e he ⟨C, hC⟩ => ?_⟩
  have hint : Integrable e ((K ∘ₖ Kernel.const Unit (volume : Measure I)) ()) :=
    Integrable.of_bound he.aestronglyMeasurable C (Filter.Eventually.of_forall hC)
  have h1 := Kernel.integral_comp (η := K) (κ := Kernel.const Unit (volume : Measure I))
    (a := ()) hint
  rw [Kernel.const_apply] at h1
  rw [← h1, ← hmap, integral_map hg.aemeasurable he.aestronglyMeasurable]
