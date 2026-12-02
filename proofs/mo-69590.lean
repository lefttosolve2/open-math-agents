import OMAStatements.S_mo_69590

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_69590.main := by
  refine ⟨Measure.dirac 0, inferInstance, ?_⟩
  rintro ⟨f,ν,_,hν,rfl⟩
  rw [Measure.map_dirac] at hν
  have he := MeasurableEmbedding.subtype_coe (measurableSet_Icc (a := (0 : ℝ)) (b := 1))
  have hz : ((volume : Measure ℝ).comap Subtype.val) {f 0} = 0 := by
    rw [Measure.comap_apply Subtype.val he.injective
      (fun _ hs => he.measurableSet_image.mpr hs) _ (measurableSet_singleton _)]
    simp
  simpa using hν hz
