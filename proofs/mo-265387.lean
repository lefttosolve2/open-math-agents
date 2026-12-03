import OMAStatements.S_mo_265387

theorem OMA.solution : type_of% @OMA.S_mo_265387.main := by
  intro V _ _ f hf
  by_contra hne
  obtain ⟨v, hv⟩ : ∃ v, f v ≠ 0 := by
    by_contra h'
    push_neg at h'
    exact hne (LinearMap.ext h')
  obtain ⟨r, hr⟩ := (hf Set.univ).subset_closedBall 0
  have hmem : ((|r| + 1) / f v) • v ∈ Set.univ := Set.mem_univ _
  have := hr (Set.mem_image_of_mem f hmem)
  rw [Metric.mem_closedBall, map_smul, smul_eq_mul, div_mul_cancel₀ _ hv, Real.dist_eq, sub_zero] at this
  have h1 := le_abs_self (|r| + 1)
  have h2 := le_abs_self r
  linarith
