import OMAStatements.S_mo_434652

namespace OMA.X_mo_434652
open MeasureTheory ProbabilityTheory unitInterval
open scoped ProbabilityTheory

private theorem realize (Y : Type) [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    (K : Kernel I Y) [IsMarkovKernel K] : ∃ g : I → Y, Measurable g ∧
      ∀ e : Y → ℝ, Measurable e → (∃ C : ℝ, ∀ y, ‖e y‖ ≤ C) →
        (∫ u : I, e (g u)) = ∫ u : I, ∫ y, e y ∂K u := by
  let μ := (K ∘ₖ Kernel.const Unit (volume : Measure I)) ()
  have : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
  obtain ⟨g,hg,hm⟩ := μ.exists_measurable_map_eq
  refine ⟨g,hg,?_⟩
  rintro e he ⟨C,hC⟩
  have hi : Integrable e μ := Integrable.of_bound he.aestronglyMeasurable C (Filter.Eventually.of_forall hC)
  calc
    _ = ∫ y, e y ∂μ := by
      rw [← hm, integral_map hg.aemeasurable he.aestronglyMeasurable]
    _ = _ := by simpa [μ] using Kernel.integral_comp (a := ()) hi

end OMA.X_mo_434652

open OMA.X_mo_434652 in
theorem OMA.solution : type_of% @OMA.S_mo_434652.main := by
  exact realize
