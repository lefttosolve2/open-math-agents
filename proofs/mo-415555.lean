import OMAStatements.S_mo_415555
open OMA.S_mo_415555
open MeasureTheory TopologicalSpace
universe u
namespace OMAAux_S_mo_415555
open MeasureTheory TopologicalSpace
theorem main_aux : ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E],
    (∃ m : MeasurableSpace E, ∀ (Ω : Type u) (mΩ : MeasurableSpace Ω),
      ∀ (P : @Measure Ω mΩ), @IsProbabilityMeasure Ω mΩ P →
        ∀ X : Ω → E, @StronglyMeasurable Ω E _ mΩ X ↔ @Measurable Ω E mΩ m X) ↔
      SeparableSpace E  := by
  intro E _ _ _
  constructor
  · rintro ⟨m, h⟩
    have h1 := (h E m (@Measure.dirac E m 0) (by letI := m; infer_instance) id).2 (@measurable_id E m)
    have h2 := h1.isSeparable_range
    rw [Set.range_id] at h2
    exact isSeparable_univ_iff.1 h2
  · intro _
    refine ⟨borel E, fun Ω mΩ P _ X => ?_⟩
    letI : MeasurableSpace E := borel E
    haveI : BorelSpace E := ⟨rfl⟩
    haveI : SecondCountableTopology E := UniformSpace.secondCountable_of_separable E
    exact ⟨fun h => h.measurable, fun h => h.stronglyMeasurable⟩
end OMAAux_S_mo_415555

theorem OMA.solution : type_of% @OMA.S_mo_415555.main := by exact @OMAAux_S_mo_415555.main_aux
