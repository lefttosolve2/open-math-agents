import OMAStatements.S_mo_69590
open MeasureTheory
open OMA.S_mo_69590
namespace OMAAux_S_mo_69590

theorem main_aux :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧
      ¬ ∃ (f : ℝ → Set.Icc (0 : ℝ) 1) (ν : Measure (Set.Icc (0 : ℝ) 1)),
        AEMeasurable f μ ∧ ν ≪ (volume : Measure ℝ).comap Subtype.val ∧ μ.map f = ν  := by
  refine ⟨MeasureTheory.Measure.dirac 0, inferInstance, ?_⟩
  rintro ⟨f, ν, hf, hν, e⟩
  have h1 : ν {f 0} = 1 := by
    rw [← e, MeasureTheory.Measure.map_apply_of_aemeasurable hf (MeasurableSet.singleton _),
      MeasureTheory.Measure.dirac_apply]
    simp
  have h2 : (MeasureTheory.volume : MeasureTheory.Measure ℝ).comap
      (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) {f 0} = 0 := by
    rw [comap_subtype_coe_apply measurableSet_Icc, Set.image_singleton, Real.volume_singleton]
  rw [hν h2] at h1
  exact zero_ne_one h1
end OMAAux_S_mo_69590

theorem OMA.solution : type_of% @OMA.S_mo_69590.main := by exact @OMAAux_S_mo_69590.main_aux
