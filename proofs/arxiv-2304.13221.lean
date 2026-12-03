import OMAStatements.S_arxiv_2304_13221

namespace OMA.P_arxiv_2304_13221

open OMA.S_arxiv_2304_13221
open Set

theorem solution : ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : ℝ → E →L[ℝ] E), M 0 = ContinuousLinearMap.id ℝ E →
    (∃ C : ℝ, ∀ t ∈ Ici (0 : ℝ), ‖M t‖ ≤ C) →
    (∀ u : E, ContinuousOn (fun t => M t u) (Ici (0 : ℝ))) →
    ∀ (K : Set E), IsCompact K → ∀ (δ : ℝ), 0 < δ →
    IsCompact (⋃ t ∈ Icc 0 δ, M t '' K) := by
  intro E _ _ M _ hbdd hcont K hK δ _
  rcases hbdd with ⟨C, hC⟩
  let C' : ℝ := max C 0
  have hC'_nonneg : 0 ≤ C' := le_max_right C 0
  have hC'_le : ∀ t ∈ Ici (0 : ℝ), ‖M t‖ ≤ C' := fun t ht => (hC t ht).trans (le_max_left C 0)
  have h_eq : (⋃ t ∈ Icc 0 δ, M t '' K) = (fun p : ℝ × E => M p.1 p.2) '' (Icc 0 δ ×ˢ K) := by
    ext x
    simp only [mem_iUnion, mem_image, mem_prod, Prod.exists, exists_prop]
    constructor
    · rintro ⟨t, ht, u, hu, rfl⟩
      exact ⟨t, u, ⟨ht, hu⟩, rfl⟩
    · rintro ⟨t, u, ⟨ht, hu⟩, rfl⟩
      exact ⟨t, ht, u, hu, rfl⟩
  rw [h_eq]
  apply (isCompact_Icc.prod hK).image_of_continuousOn
  intro p₀ hp₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have ht₀ : p₀.1 ∈ Ici (0 : ℝ) := hp₀.1.1
  have hcont₀ := (Metric.continuousWithinAt_iff.mp (hcont p₀.2 p₀.1 ht₀)) (ε / 2) (half_pos hε)
  rcases hcont₀ with ⟨η₁, hη₁, hη₁_bound⟩
  refine ⟨min η₁ (ε / (2 * (C' + 1))), lt_min hη₁ (div_pos hε (by positivity)), ?_⟩
  intro p hp hdist
  have ht_nonneg : p.1 ∈ Ici (0 : ℝ) := hp.1.1
  have hdist_t : dist p.1 p₀.1 < η₁ :=
    lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hdist (min_le_left _ _))
  have hdist_u : dist p.2 p₀.2 < ε / (2 * (C' + 1)) :=
    lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hdist (min_le_right _ _))
  have h1 : dist (M p.1 p₀.2) (M p₀.1 p₀.2) < ε / 2 := hη₁_bound ht_nonneg hdist_t
  have h2 : ‖M p.1 (p.2 - p₀.2)‖ ≤ C' * (ε / (2 * (C' + 1))) := by
    calc ‖M p.1 (p.2 - p₀.2)‖
        ≤ ‖M p.1‖ * ‖p.2 - p₀.2‖ := (M p.1).le_opNorm _
      _ ≤ C' * dist p.2 p₀.2 := by
          rw [← dist_eq_norm]
          exact mul_le_mul (hC'_le p.1 ht_nonneg) le_rfl dist_nonneg hC'_nonneg
      _ ≤ C' * (ε / (2 * (C' + 1))) := mul_le_mul_of_nonneg_left hdist_u.le hC'_nonneg
  have h3 : C' * (ε / (2 * (C' + 1))) ≤ ε / 2 := by
    have hpos : (0 : ℝ) < 2 * (C' + 1) := by positivity
    rw [mul_div_assoc', div_le_iff₀ hpos]
    nlinarith
  have htri : dist (M p.1 p.2) (M p₀.1 p₀.2) ≤
      ‖M p.1 (p.2 - p₀.2)‖ + dist (M p.1 p₀.2) (M p₀.1 p₀.2) := by
    rw [dist_eq_norm, dist_eq_norm]
    have heq : M p.1 p.2 - M p₀.1 p₀.2 = M p.1 (p.2 - p₀.2) + (M p.1 p₀.2 - M p₀.1 p₀.2) := by
      rw [map_sub]
      abel
    rw [heq]
    exact norm_add_le _ _
  linarith

end OMA.P_arxiv_2304_13221

theorem OMA.solution : type_of% @OMA.S_arxiv_2304_13221.main := OMA.P_arxiv_2304_13221.solution
