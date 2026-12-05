import OMAStatements.S_mo_471236
import Mathlib
open MeasureTheory
open scoped BoundedContinuousFunction
theorem OMA.solution : type_of% @OMA.S_mo_471236.main := by
  intro X Y Z _ _ _ _ _ _ _ _ _ ν ρ _ _ F hF g hg hc hs
  dsimp only
  have hz (y : Y) : Measurable (fun z => g (y,z)) := hg.comp (measurable_const.prodMk measurable_id)
  constructor
  · rw [Measure.map_map hF hg, show F ∘ g = Prod.fst by funext p; exact hs p.1 p.2, Measure.map_fst_prod, measure_univ, one_smul]
  constructor
  · intro A hA
    simp only [Measure.map_apply hg hA, Measure.map_apply (hz _) hA]
    exact ⟨measurable_measure_prodMk_left (hg hA), Measure.prod_apply (hg hA)⟩
  constructor
  · intro y
    rw [Measure.map_apply (hz y) (hF (measurableSet_singleton y))]
    simp [Set.preimage, hs]
  · intro f
    simp_rw [integral_map (hz _).aemeasurable f.continuous.measurable.aestronglyMeasurable]
    apply continuous_of_dominated (bound := fun _ => ‖f‖)
    · intro y
      exact (f.continuous.measurable.comp (hz y)).aestronglyMeasurable
    · intro y
      exact Filter.Eventually.of_forall fun z => f.norm_coe_le_norm _
    · exact integrable_const _
    · exact Filter.Eventually.of_forall fun z => f.continuous.comp (hc z)
