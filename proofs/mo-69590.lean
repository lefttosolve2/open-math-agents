import OMAStatements.S_mo_69590
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_69590.main := by
  refine ⟨MeasureTheory.Measure.dirac 0, inferInstance, ?_⟩
  rintro ⟨f, ν, hf, hac, hmap⟩
  have h0 : ((MeasureTheory.volume : MeasureTheory.Measure ℝ).comap Subtype.val) {f 0} = 0 := by
    rw [comap_subtype_coe_apply measurableSet_Icc, Set.image_singleton]
    exact Real.volume_singleton
  have h1 : ν {f 0} = 0 := hac h0
  rw [← hmap, MeasureTheory.Measure.map_apply_of_aemeasurable hf (MeasurableSet.singleton _)] at h1
  rw [MeasureTheory.Measure.dirac_apply_of_mem (Set.mem_preimage.mpr (Set.mem_singleton _))] at h1
  exact one_ne_zero h1
