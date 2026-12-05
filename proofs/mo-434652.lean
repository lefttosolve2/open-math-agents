import OMAStatements.S_mo_434652
import Mathlib

open MeasureTheory ProbabilityTheory

theorem OMA.solution : type_of% @OMA.S_mo_434652.main := by
  intro Y _ _ _ K _
  obtain ⟨f, hf, hmap⟩ := ProbabilityTheory.Kernel.exists_measurable_map_eq_unitInterval
    (ProbabilityTheory.Kernel.comp K
      (ProbabilityTheory.Kernel.const Unit (volume : Measure unitInterval)))
  have hg : Measurable (f ()) := hf.of_uncurry_left
  refine ⟨f (), hg, fun e he hb => ?_⟩
  obtain ⟨C, hC⟩ := hb
  have hi : Integrable e ((ProbabilityTheory.Kernel.comp K
      (ProbabilityTheory.Kernel.const Unit (volume : Measure unitInterval))) ()) :=
    Integrable.of_bound he.aestronglyMeasurable C (Filter.Eventually.of_forall hC)
  rw [← integral_map hg.aemeasurable he.aestronglyMeasurable, hmap (),
    ProbabilityTheory.Kernel.integral_comp hi, ProbabilityTheory.Kernel.const_apply]
