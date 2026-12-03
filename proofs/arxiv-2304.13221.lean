import OMAStatements.S_arxiv_2304_13221

open Set in
theorem OMA.solution : type_of% @OMA.S_arxiv_2304_13221.main := by
  intro E _ _ M _ hbd hcont K hK δ _
  obtain ⟨C, hC⟩ := hbd
  have hC0 : 0 ≤ C := le_trans (norm_nonneg _) (hC 0 (le_refl (0:ℝ)))
  have hset : (⋃ t ∈ Icc (0 : ℝ) δ, M t '' K) =
      (fun p : ℝ × E => M p.1 p.2) '' (Icc 0 δ ×ˢ K) := by
    ext y
    simp only [mem_iUnion, mem_image, mem_prod, Prod.exists]
    constructor
    · rintro ⟨t, ht, u, hu, rfl⟩
      exact ⟨t, u, ⟨ht, hu⟩, rfl⟩
    · rintro ⟨t, u, ⟨ht, hu⟩, rfl⟩
      exact ⟨t, ht, u, hu, rfl⟩
  rw [hset]
  apply (isCompact_Icc.prod hK).image_of_continuousOn
  rintro ⟨t, u⟩ ⟨ht, _⟩
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hct := hcont u t (Icc_subset_Ici_self ht)
  rw [Metric.continuousWithinAt_iff] at hct
  obtain ⟨δ1, hδ1, h1⟩ := hct (ε / 2) (by positivity)
  refine ⟨min δ1 (ε / (2 * (C + 1))), lt_min hδ1 (by positivity), ?_⟩
  rintro ⟨s, v⟩ ⟨hs, _⟩ hd
  rw [Prod.dist_eq] at hd
  have hds : dist s t < δ1 := lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hd (min_le_left _ _))
  have hdv : dist v u < ε / (2 * (C + 1)) :=
    lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hd (min_le_right _ _))
  have hs0 : s ∈ Ici (0 : ℝ) := Icc_subset_Ici_self hs
  have e1 := h1 hs0 hds
  have e2 : ‖M s (v - u)‖ ≤ C * ‖v - u‖ :=
    le_trans ((M s).le_opNorm _) (mul_le_mul_of_nonneg_right (hC s hs0) (norm_nonneg _))
  simp only [dist_eq_norm] at e1 hdv ⊢
  have hsplit : M s v - M t u = M s (v - u) + (M s u - M t u) := by
    rw [map_sub]; abel
  rw [hsplit]
  have e3 : C * ‖v - u‖ ≤ C * (ε / (2 * (C + 1))) := mul_le_mul_of_nonneg_left hdv.le hC0
  have e4 : C * (ε / (2 * (C + 1))) < ε / 2 := by
    rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  calc ‖M s (v - u) + (M s u - M t u)‖ ≤ ‖M s (v - u)‖ + ‖M s u - M t u‖ := norm_add_le _ _
    _ < ε := by linarith
