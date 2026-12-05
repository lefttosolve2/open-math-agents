import OMAStatements.S_mo_69590

open OMA.S_mo_69590

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_69590.main := by
  refine ⟨Measure.dirac 0, inferInstance, ?_⟩
  rintro ⟨f, ν, hf, habs, hmap⟩
  have hz : ν {f 0} = 0 := by
    apply habs
    rw [(MeasurableEmbedding.subtype_coe isClosed_Icc.measurableSet).comap_apply]
    simp
  have ho : ν {f 0} = 1 := by
    rw [← hmap, Measure.map_apply_of_aemeasurable hf (measurableSet_singleton _)]
    exact Measure.dirac_apply_of_mem (by simp)
  exact zero_ne_one (hz.symm.trans ho)
