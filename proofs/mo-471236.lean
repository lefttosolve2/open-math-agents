import OMAStatements.S_mo_471236
import Mathlib

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_471236.main := by
  intro X Y Z _ _ _ _ _ _ _ _ _ ν ρ _ _ F hF g hg hgc hFg μ K
  have hgy : ∀ y, Measurable (fun z => g (y, z)) := fun y => hg.comp measurable_prodMk_left
  have hK : ∀ y A, MeasurableSet A → K y A = ρ (Prod.mk y ⁻¹' (g ⁻¹' A)) := by
    intro y A hA
    show (ρ.map (fun z => g (y, z))) A = _
    rw [Measure.map_apply (hgy y) hA]
    rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · show ((ν.prod ρ).map g).map F = ν
    rw [Measure.map_map hF hg]
    have : F ∘ g = Prod.fst := by
      funext p; exact hFg p.1 p.2
    rw [this, Measure.map_fst_prod, measure_univ, one_smul]
  · intro A hA
    refine ⟨?_, ?_⟩
    · have := measurable_measure_prodMk_left (ν := ρ) (hg hA)
      have e : (fun y => K y A) = fun y => ρ (Prod.mk y ⁻¹' (g ⁻¹' A)) := by
        funext y; exact hK y A hA
      rw [e]; exact this
    · show ((ν.prod ρ).map g) A = _
      rw [Measure.map_apply hg hA, Measure.prod_apply (hg hA)]
      refine lintegral_congr fun y => ?_
      exact (hK y A hA).symm
  · intro y
    have hm : MeasurableSet (F ⁻¹' {y}) := hF (measurableSet_singleton y)
    rw [hK y _ hm]
    have : Prod.mk y ⁻¹' (g ⁻¹' (F ⁻¹' {y})) = Set.univ := by
      ext z; simp [hFg]
    rw [this, measure_univ]
  · intro f
    have hint : ∀ y, ∫ x, f x ∂K y = ∫ z, f (g (y, z)) ∂ρ := by
      intro y
      show ∫ x, f x ∂(ρ.map (fun z => g (y, z))) = _
      rw [integral_map (hgy y).aemeasurable f.continuous.aestronglyMeasurable]
    simp_rw [hint]
    refine continuous_of_dominated (bound := fun _ => ‖f‖) ?_ ?_ ?_ ?_
    · intro y
      exact (f.continuous.measurable.comp (hgy y)).aestronglyMeasurable
    · intro y
      exact Filter.Eventually.of_forall fun z => f.norm_coe_le_norm _
    · exact integrable_const _
    · exact Filter.Eventually.of_forall fun z => f.continuous.comp (hgc z)
