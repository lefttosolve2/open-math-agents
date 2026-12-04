import OMAStatements.S_arxiv_2304_13221

open Set

theorem OMA.solution : type_of% @OMA.S_arxiv_2304_13221.main := by
  intro E _ _ M _ hbdd hstrong K hK δ _
  obtain ⟨C, hC⟩ := hbdd
  let C' : ℝ := max C 0 + 1
  have hC'_pos : 0 < C' := by positivity
  have hM_le : ∀ t ∈ Ici (0 : ℝ), ‖M t‖ ≤ C' := fun t ht =>
    (hC t ht).trans ((le_max_left C 0).trans (by linarith))
  have himage : (⋃ t ∈ Icc (0 : ℝ) δ, M t '' K) =
      (fun p : ℝ × E => M p.1 p.2) '' (Icc (0 : ℝ) δ ×ˢ K) := by
    ext y
    simp only [mem_iUnion, mem_image, mem_prod, Prod.exists]
    constructor
    · rintro ⟨t, ht, u, hu, rfl⟩; exact ⟨t, u, ⟨ht, hu⟩, rfl⟩
    · rintro ⟨t, u, ⟨ht, hu⟩, rfl⟩; exact ⟨t, ht, u, hu, rfl⟩
  rw [himage]
  refine (isCompact_Icc.prod hK).image_of_continuousOn ?_
  rintro ⟨t₀, u₀⟩ ⟨ht₀, _⟩
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have ht₀_ici : t₀ ∈ Ici (0 : ℝ) := ht₀.1
  obtain ⟨δ₁, hδ₁, hcont_t⟩ :=
    (Metric.continuousWithinAt_iff.mp (hstrong u₀ t₀ ht₀_ici)) (ε / 2) (half_pos hε)
  refine ⟨min δ₁ (ε / (2 * C')), lt_min hδ₁ (by positivity), ?_⟩
  rintro ⟨t, u⟩ ⟨ht, _⟩ hdist
  have ht_ici : t ∈ Ici (0 : ℝ) := ht.1
  rw [Prod.dist_eq, max_lt_iff] at hdist
  have hd_t : dist t t₀ < δ₁ := hdist.1.trans_le (min_le_left _ _)
  have hd_u : dist u u₀ < ε / (2 * C') := hdist.2.trans_le (min_le_right _ _)
  have h1 : ‖M t u₀ - M t₀ u₀‖ < ε / 2 := by
    simpa [dist_eq_norm] using hcont_t ht_ici hd_t
  have h2 : ‖M t (u - u₀)‖ < ε / 2 := by
    calc ‖M t (u - u₀)‖
        ≤ ‖M t‖ * ‖u - u₀‖ := ContinuousLinearMap.le_opNorm (M t) (u - u₀)
      _ ≤ C' * ‖u - u₀‖ := mul_le_mul_of_nonneg_right (hM_le t ht_ici) (norm_nonneg _)
      _ < C' * (ε / (2 * C')) := by
          rw [← dist_eq_norm]
          exact mul_lt_mul_of_pos_left hd_u hC'_pos
      _ = ε / 2 := by field_simp [hC'_pos.ne']
  rw [dist_eq_norm]
  have hsplit : M t u - M t₀ u₀ = M t (u - u₀) + (M t u₀ - M t₀ u₀) := by
    rw [map_sub]; abel
  rw [hsplit]
  exact (norm_add_le _ _).trans_lt (by linarith)
