import OMAReductions.R_mo_155196_R2
-- Step mo-155196.R2.H3: hypothesis H3 of reduction mo-155196.R2
-- Credit: @lennyRug
-- H3 := ∀ v : Fin 3 → Plane, (interior (convexHull ℝ (Set.range v))).Nonempty → AffineIndependent ℝ v
theorem OMA.solution : OMA.R_mo_155196_R2.H3 := by
  intro v h
  rw [interior_convexHull_nonempty_iff_affineSpan_eq_top] at h
  have hc : Fintype.card (Fin 3) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) + 1 := by simp
  exact (affineIndependent_iff_finrank_vectorSpan_eq ℝ v hc).mpr (by
    rw [← direction_affineSpan, h, AffineSubspace.direction_top, finrank_top])
