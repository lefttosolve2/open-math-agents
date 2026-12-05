import OMAStatements.S_mo_415555

namespace OMA.P_mo_415555

open OMA.S_mo_415555
open MeasureTheory TopologicalSpace

universe u

private lemma stronglyMeasurable_iff_measurable_of_sep
    (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [m : MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (Ω : Type u) (mΩ : MeasurableSpace Ω) (X : Ω → E) :
    @StronglyMeasurable Ω E _ mΩ X ↔ @Measurable Ω E mΩ m X :=
  stronglyMeasurable_iff_measurable

theorem solution : ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E],
    (∃ m : MeasurableSpace E, ∀ (Ω : Type u) (mΩ : MeasurableSpace Ω),
      ∀ (P : @Measure Ω mΩ), @IsProbabilityMeasure Ω mΩ P →
        ∀ X : Ω → E, @StronglyMeasurable Ω E _ mΩ X ↔ @Measurable Ω E mΩ m X) ↔
      SeparableSpace E := by
  intro E _ _ _
  constructor
  · rintro ⟨m, hm⟩
    have hsm : @StronglyMeasurable E E _ m id :=
      (hm E m (@Measure.dirac E m 0) (@Measure.dirac.isProbabilityMeasure E m 0) id).mpr
        (@measurable_id E m)
    have hsep : IsSeparable (Set.range (id : E → E)) := hsm.isSeparable_range
    rw [Set.range_id] at hsep
    exact isSeparable_univ_iff.mp hsep
  · intro hsep
    refine ⟨borel E, fun Ω mΩ _ _ X => ?_⟩
    exact @stronglyMeasurable_iff_measurable_of_sep E _ _ _ (borel E) (@BorelSpace.mk E _ (borel E) rfl)
      (@UniformSpace.secondCountable_of_separable E _ _ hsep) Ω mΩ X

end OMA.P_mo_415555

theorem OMA.solution : type_of% @OMA.S_mo_415555.main := OMA.P_mo_415555.solution
