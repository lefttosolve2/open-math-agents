import OMAStatements.S_mo_235845

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_235845.main := by
  intro α center radius hα hd huniq r
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (IntermediateField.adjoin ℚ ({α} : Set ℂ)).add_mem
      (IntermediateField.subset_adjoin _ _ (Set.mem_singleton α))
      ((IntermediateField.adjoin ℚ ({α} : Set ℂ)).algebraMap_mem r)
  · simpa using (minpoly.add_algebraMap (A := ℚ) (x := α) r).symm
  · simp [natDegree_comp]
  · simpa using hd
  · intro z hdist hroot
    rw [aeval_comp] at hroot
    have hroot' : aeval (z - (r : ℂ)) (minpoly ℚ α) = 0 := by simpa using hroot
    have hdist' : dist (z - (r : ℂ)) center < radius := by
      rw [dist_eq_norm] at hdist ⊢
      convert hdist using 2 <;> ring
    exact (sub_eq_iff_eq_add).mp (huniq _ hdist' hroot')
