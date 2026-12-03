import OMAStatements.S_mo_434652

namespace OMA.P_mo_434652

open OMA.S_mo_434652
open MeasureTheory ProbabilityTheory unitInterval

theorem solution : ∀ (Y : Type) [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    (K : Kernel I Y) [IsMarkovKernel K], ∃ g : I → Y, Measurable g ∧
      ∀ e : Y → ℝ, Measurable e → (∃ C : ℝ, ∀ y, ‖e y‖ ≤ C) →
        (∫ u : I, e (g u)) = ∫ u : I, ∫ y, e y ∂K u := by
  intro Y _ _ _ K _
  obtain ⟨g, hg_meas, hg_map⟩ :=
    Measure.exists_measurable_map_eq (K ∘ₘ (volume : Measure I))
  refine ⟨g, hg_meas, fun e he ⟨C, hC⟩ => ?_⟩
  have he_int_compProd : Integrable (fun p : I × Y => e p.2) ((volume : Measure I).compProd K) :=
    Integrable.of_bound (he.comp measurable_snd).aestronglyMeasurable C
      (Filter.Eventually.of_forall fun p => hC p.2)
  have h1 : (∫ u : I, e (g u)) = ∫ y, e y ∂((volume : Measure I).map g) :=
    (integral_map hg_meas.aemeasurable he.aestronglyMeasurable).symm
  have h2 : (∫ y, e y ∂(K ∘ₘ (volume : Measure I))) =
      ∫ p : I × Y, e p.2 ∂((volume : Measure I).compProd K) := by
    rw [← Measure.snd_compProd, Measure.snd,
      integral_map measurable_snd.aemeasurable he.aestronglyMeasurable]
  rw [h1, hg_map, h2, Measure.integral_compProd he_int_compProd]

end OMA.P_mo_434652

theorem OMA.solution : type_of% @OMA.S_mo_434652.main := OMA.P_mo_434652.solution
