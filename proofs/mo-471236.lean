import OMAStatements.S_mo_471236
import Mathlib

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_471236.main := by
  intro X Y Z _ _ _ _ _ _ _ _ _ ν ρ _ _ F hF g hg hcont hFg μ K
  have hgy (y : Y) : Measurable (fun z => g (y, z)) := hg.comp measurable_prodMk_left
  dsimp only [μ, K]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Measure.map_map hF hg, show F ∘ g = Prod.fst from funext (fun p => hFg p.1 p.2)]
    simp [Measure.map_fst_prod]
  · intro A hA
    have hK (y : Y) := Measure.map_apply (μ := ρ) (hgy y) hA
    simp_rw [hK, Measure.map_apply hg hA, Measure.prod_apply (hg hA)]
    exact ⟨measurable_measure_prodMk_left (hg hA), rfl⟩
  · intro y
    rw [Measure.map_apply (hgy y) (hF (measurableSet_singleton y))]
    have e : (fun z => g (y, z)) ⁻¹' (F ⁻¹' {y}) = Set.univ := by
      ext z
      simp [hFg]
    rw [e, measure_univ]
  · intro f
    have e (y : Y) := integral_map (μ := ρ) (hgy y).aemeasurable
      f.continuous.measurable.aestronglyMeasurable
    simp_rw [e]
    exact continuous_of_dominated
      (fun y => (f.continuous.measurable.comp (hgy y)).aestronglyMeasurable)
      (fun _ => Filter.Eventually.of_forall (fun _ => f.norm_coe_le_norm _))
      (integrable_const ‖f‖)
      (Filter.Eventually.of_forall (fun z => f.continuous.comp (hcont z)))
