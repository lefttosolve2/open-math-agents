import OMAStatements.S_arxiv_2304_13221
import Mathlib

open OMA.S_arxiv_2304_13221
open Set
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_arxiv_2304_13221.main := by
  intro E _ _ M _ ⟨C, hC⟩ hcont K hK δ hδ
  have hC_nn : 0 ≤ max C 0 := le_max_right C 0
  have hC' : ∀ t ∈ Ici (0 : ℝ), ‖M t‖ ≤ max C 0 := fun t ht => le_trans (hC t ht) (le_max_left C 0)
  have hEq : (⋃ t ∈ Icc (0 : ℝ) δ, M t '' K) =
      (fun p : ℝ × E => M p.1 p.2) '' (Icc (0 : ℝ) δ ×ˢ K) := by
    ext y
    simp only [mem_iUnion, mem_image, mem_prod, Prod.exists]
    constructor
    · rintro ⟨t, ht, u, hu, rfl⟩; exact ⟨t, u, ⟨ht, hu⟩, rfl⟩
    · rintro ⟨t, u, ⟨ht, hu⟩, rfl⟩; exact ⟨t, ht, u, hu, rfl⟩
  rw [hEq]
  refine (isCompact_Icc.prod hK).image_of_continuousOn ?_
  rw [Metric.continuousOn_iff]
  rintro ⟨t₀, u₀⟩ ⟨ht₀, hu₀⟩ ε hε
  have ht₀_nn : t₀ ∈ Ici (0 : ℝ) := ht₀.1
  have hcont_t := (Metric.continuousOn_iff.mp (hcont u₀)) t₀ ht₀_nn (ε / 2) (half_pos hε)
  obtain ⟨δ₁, hδ₁, hM_t⟩ := hcont_t
  let C' : ℝ := max C 0 + 1
  have hC'_pos : 0 < C' := by dsimp only [C']; linarith
  refine ⟨min δ₁ (ε / (2 * C')), lt_min hδ₁ (by positivity), ?_⟩
  rintro ⟨t, u⟩ ⟨ht, _⟩ hdist
  have hdt : dist t t₀ < δ₁ := lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hdist (min_le_left _ _))
  have hdu : dist u u₀ < ε / (2 * C') :=
    lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hdist (min_le_right _ _))
  have h1 : dist (M t u₀) (M t₀ u₀) < ε / 2 := hM_t t ht.1 hdt
  have h2 : dist (M t u) (M t u₀) < ε / 2 := by
    rw [dist_eq_norm, ← map_sub]
    calc ‖M t (u - u₀)‖ ≤ ‖M t‖ * ‖u - u₀‖ := ContinuousLinearMap.le_opNorm (M t) (u - u₀)
      _ ≤ max C 0 * dist u u₀ := by
          rw [dist_eq_norm]
          exact mul_le_mul_of_nonneg_right (hC' t ht.1) (norm_nonneg _)
      _ ≤ C' * dist u u₀ := mul_le_mul_of_nonneg_right (by dsimp only [C']; linarith) dist_nonneg
      _ < C' * (ε / (2 * C')) := mul_lt_mul_of_pos_left hdu hC'_pos
      _ = ε / 2 := by field_simp [ne_of_gt hC'_pos]
  calc dist (M t u) (M t₀ u₀) ≤ dist (M t u) (M t u₀) + dist (M t u₀) (M t₀ u₀) := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add h2 h1
    _ = ε := add_halves ε
