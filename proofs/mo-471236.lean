import OMAStatements.S_mo_471236
open MeasureTheory


theorem OMA.solution : type_of% @OMA.S_mo_471236.main := by
  intro X Y Z _ _ _ _ _ _ _ _ _ ν ρ _ _ F hF g hg hcont hFg
  intro μ K
  have hgy : ∀ y, Measurable fun z => g (y, z) := fun y => hg.comp measurable_prodMk_left
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [μ]
    rw [Measure.map_map hF hg]
    have : F ∘ g = Prod.fst := by funext p; exact hFg p.1 p.2
    rw [this, Measure.map_fst_prod]
    simp
  · intro A hA
    have hgA : MeasurableSet (g ⁻¹' A) := hg hA
    refine ⟨?_, ?_⟩
    · simp only [K]
      have : (fun y => (ρ.map fun z => g (y, z)) A) = fun y => ρ (Prod.mk y ⁻¹' (g ⁻¹' A)) := by
        funext y; rw [Measure.map_apply (hgy y) hA]; rfl
      rw [this]
      exact measurable_measure_prodMk_left hgA
    · simp only [μ, K]
      rw [Measure.map_apply hg hA, Measure.prod_apply hgA]
      refine lintegral_congr fun y => ?_
      rw [Measure.map_apply (hgy y) hA]; rfl
  · intro y
    simp only [K]
    rw [Measure.map_apply (hgy y) (hF (measurableSet_singleton y))]
    have : (fun z => g (y, z)) ⁻¹' (F ⁻¹' {y}) = Set.univ := by
      ext z; simp [hFg]
    rw [this]; simp
  · intro f
    simp only [K]
    have hfm : StronglyMeasurable f := f.continuous.measurable.stronglyMeasurable
    have e : (fun y => ∫ x, f x ∂(ρ.map fun z => g (y, z))) = fun y => ∫ z, f (g (y, z)) ∂ρ := by
      funext y
      rw [integral_map (hgy y).aemeasurable hfm.aestronglyMeasurable]
    rw [e]
    refine continuous_of_dominated (bound := fun _ => ‖f‖) ?_ ?_ ?_ ?_
    · intro y
      exact (hfm.comp_measurable (hgy y)).aestronglyMeasurable
    · intro y
      exact Filter.Eventually.of_forall fun z => f.norm_coe_le_norm _
    · exact integrable_const _
    · exact Filter.Eventually.of_forall fun z => f.continuous.comp (hcont z)
