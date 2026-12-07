import OMAReductions.R_mo_179898_R1

open OMA.S_mo_179898

/-- Stereographic charts from opposite poles omit distinct singletons. -/
theorem OMA.solution : OMA.R_mo_179898_R1.H1 := by
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 5)) = 4 + 1) :=
    ⟨by simp⟩
  obtain ⟨v, hv⟩ := (NormedSpace.sphere_nonempty
    (x := (0 : EuclideanSpace ℝ (Fin 5))) (r := 1)).mpr zero_le_one
  let a : FourSphere := ⟨v, hv⟩
  refine ⟨stereographic' 4 a, stereographic' 4 (-a), fun x => ?_⟩
  rw [stereographic'_source, stereographic'_source]
  change x ≠ a ∨ x ≠ -a
  by_cases h : x = a
  · subst x; exact Or.inr (ne_neg_of_mem_unit_sphere ℝ a)
  · exact Or.inl h
