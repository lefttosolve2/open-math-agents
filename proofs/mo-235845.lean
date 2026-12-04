import OMAStatements.S_mo_235845

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_235845.main := by
  intro α center radius hα hball huniq r
  dsimp only
  have hmap : algebraMap ℚ ℂ r = (r:ℂ) := by norm_num
  refine ⟨?_,?_,?_,?_,?_⟩
  · exact (IntermediateField.adjoin ℚ {α}).add_mem
      (IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton α))
      (hmap ▸ IntermediateField.algebraMap_mem _ r)
  · rw [← hmap, minpoly.add_algebraMap]
  · simp [Polynomial.natDegree_comp, Polynomial.natDegree_X_sub_C]
  · simpa only [dist_add_right] using hball
  · intro z hz hroot
    have he : aeval (z - (r:ℂ)) (minpoly ℚ α) = 0 := by
      rw [Polynomial.aeval_comp] at hroot
      simpa only [map_sub, aeval_X, aeval_C, hmap] using hroot
    have hd : dist (z - (r:ℂ)) center < radius := by
      rw [← dist_add_right (z-(r:ℂ)) center (r:ℂ), sub_add_cancel]
      exact hz
    exact sub_eq_iff_eq_add.mp (huniq _ hd he)
