import OMAStatements.S_arxiv_2304_13221
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2304_13221.main := by
  intro E _ _ M _ hC hcont K hK δ hδ
  obtain ⟨C, hC⟩ := hC
  have hΦ : ContinuousOn (fun p : ℝ × E => M p.1 p.2) (Set.Icc (0:ℝ) δ ×ˢ K) := by
    rw [Metric.continuousOn_iff]
    rintro ⟨t₀, u₀⟩ ⟨ht₀, hu₀⟩ ε hε
    have ht₀' : t₀ ∈ Set.Ici (0:ℝ) := ht₀.1
    obtain ⟨η₁, hη₁, h1⟩ :=
      Metric.continuousOn_iff.mp (hcont u₀) t₀ ht₀' (ε / 2) (by positivity)
    refine ⟨min η₁ (ε / (2 * (|C| + 1))), lt_min hη₁ (by positivity), ?_⟩
    rintro ⟨t, u⟩ ⟨ht, hu⟩ hdist
    rw [Prod.dist_eq, max_lt_iff] at hdist
    obtain ⟨hd1, hd2⟩ := hdist
    simp only at hd1 hd2 ⊢
    have ht' : t ∈ Set.Ici (0:ℝ) := ht.1
    have h2 : dist (M t u₀) (M t₀ u₀) < ε / 2 :=
      h1 t ht' (lt_of_lt_of_le hd1 (min_le_left _ _))
    have h3 : dist (M t u) (M t u₀) ≤ |C| * dist u u₀ := by
      rw [dist_eq_norm, dist_eq_norm, ← map_sub]
      calc ‖M t (u - u₀)‖ ≤ ‖M t‖ * ‖u - u₀‖ := (M t).le_opNorm _
        _ ≤ |C| * ‖u - u₀‖ := by
          apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
          exact (hC t ht').trans (le_abs_self C)
    have h4 : |C| * dist u u₀ < ε / 2 := by
      have h5 : dist u u₀ < ε / (2 * (|C| + 1)) :=
        lt_of_lt_of_le hd2 (min_le_right _ _)
      have hpos : 0 < 2 * (|C| + 1) := by positivity
      rw [lt_div_iff₀ hpos] at h5
      nlinarith [abs_nonneg C, dist_nonneg (x := u) (y := u₀)]
    calc dist (M t u) (M t₀ u₀)
        ≤ dist (M t u) (M t u₀) + dist (M t u₀) (M t₀ u₀) := dist_triangle _ _ _
      _ < ε := by linarith
  have hcomp := (isCompact_Icc.prod hK).image_of_continuousOn hΦ
  convert hcomp using 1
  ext x
  simp only [Set.mem_iUnion, Set.mem_image, Set.mem_prod, Prod.exists]
  constructor
  · rintro ⟨t, ht, u, hu, rfl⟩
    exact ⟨t, u, ⟨ht, hu⟩, rfl⟩
  · rintro ⟨t, u, ⟨ht, hu⟩, rfl⟩
    exact ⟨t, ht, u, hu, rfl⟩
