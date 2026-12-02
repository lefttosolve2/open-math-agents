import OMAStatements.S_mo_69590
import Mathlib

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_69590.main := by
  refine ⟨Measure.dirac 0, inferInstance, ?_⟩
  rintro ⟨f, ν, hf, hν, hmap⟩
  have h1 : ν {f 0} = 1 := by
    rw [← hmap, Measure.map_apply_of_aemeasurable hf (measurableSet_singleton _)]
    exact Measure.dirac_apply_of_mem rfl
  have h2 : ((volume : Measure ℝ).comap Subtype.val) {f 0} = 0 := by
    rw [comap_subtype_coe_apply measurableSet_Icc, Set.image_singleton]
    exact Real.volume_singleton
  rw [hν h2] at h1
  exact zero_ne_one h1
