import OMAStatements.S_mo_69590

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_69590.main := by
  refine ⟨Measure.dirac (0 : ℝ), inferInstance, ?_⟩
  rintro ⟨f, ν, hf, hνac, hmap⟩
  let y : Set.Icc (0 : ℝ) 1 := f 0
  have h1 : ν {y} = 1 := by
    rw [← hmap, Measure.map_apply_of_aemeasurable hf (MeasurableSet.singleton y)]
    exact Measure.dirac_apply_of_mem (Set.mem_preimage.mpr (Set.mem_singleton y))
  have h0 : ((volume : Measure ℝ).comap Subtype.val) {y} = 0 := by
    rw [Measure.comap_apply Subtype.val Subtype.val_injective
      (fun s hs => MeasurableEmbedding.subtype_coe measurableSet_Icc |>.measurableSet_image.mpr hs) _
      (MeasurableSet.singleton y)]
    simp [Set.image_singleton]
  have hν0 : ν {y} = 0 := hνac h0
  rw [h1] at hν0
  exact one_ne_zero hν0
