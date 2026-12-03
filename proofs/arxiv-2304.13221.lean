import OMAStatements.S_arxiv_2304_13221
import Mathlib



theorem OMA.solution : type_of% @OMA.S_arxiv_2304_13221.main := by
  intro E _ _ M hM0 hbound hcont K hK δ hδ
  obtain ⟨C, hC⟩ := hbound
  have hC0 : 0 ≤ C := le_trans (norm_nonneg _) (hC 0 (Set.mem_Ici.mpr le_rfl))
  have hpos : 0 < C + 1 := by linarith
  have hne : C + 1 ≠ 0 := hpos.ne'
  have himg : (⋃ t ∈ Set.Icc (0:ℝ) δ, M t '' K)
      = (fun p : ℝ × E => M p.1 p.2) '' (Set.Icc (0:ℝ) δ ×ˢ K) := by
    ext y
    constructor
    · intro hy
      obtain ⟨t, ht, hy'⟩ := Set.mem_iUnion₂.mp hy
      obtain ⟨u, hu, rfl⟩ := hy'
      exact ⟨(t, u), ⟨ht, hu⟩, rfl⟩
    · rintro ⟨⟨t, u⟩, ⟨ht, hu⟩, rfl⟩
      exact Set.mem_iUnion₂.mpr ⟨t, ht, ⟨u, hu, rfl⟩⟩
  rw [himg]
  apply (isCompact_Icc.prod hK).image_of_continuousOn
  rintro ⟨s, v⟩ ⟨hs, hv⟩
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨η₁, hη₁, hη⟩ := Metric.continuousWithinAt_iff.mp
    (hcont v s (Set.mem_Ici.mpr hs.1)) (ε/2) (half_pos hε)
  refine ⟨min η₁ (ε / (2 * (C + 1))), lt_min hη₁ (by positivity), ?_⟩
  rintro ⟨t, u⟩ ⟨ht, hu⟩ hdist
  rw [Prod.dist_eq, max_lt_iff] at hdist
  obtain ⟨hd1, hd2⟩ := hdist
  have h1 : dist (M t v) (M s v) < ε / 2 :=
    hη (Set.mem_Ici.mpr ht.1) (lt_of_lt_of_le hd1 (min_le_left _ _))
  have h2 : ‖M t (u - v)‖ ≤ C * ‖u - v‖ :=
    le_trans ((M t).le_opNorm _)
      (mul_le_mul_of_nonneg_right (hC t (Set.mem_Ici.mpr ht.1)) (norm_nonneg _))
  have h3 : ‖u - v‖ < ε / (2 * (C + 1)) := by
    rw [← dist_eq_norm]
    exact lt_of_lt_of_le hd2 (min_le_right _ _)
  have h4 : C * ‖u - v‖ ≤ (C + 1) * ‖u - v‖ := by nlinarith [norm_nonneg (u - v)]
  have h5 : (C + 1) * ‖u - v‖ < ε / 2 := by
    calc (C + 1) * ‖u - v‖ < (C + 1) * (ε / (2 * (C + 1))) := mul_lt_mul_of_pos_left h3 hpos
      _ = ε / 2 := by first | (field_simp; ring) | field_simp
  show dist (M t u) (M s v) < ε
  calc dist (M t u) (M s v) ≤ dist (M t u) (M t v) + dist (M t v) (M s v) := dist_triangle _ _ _
    _ < ε := by
      rw [dist_eq_norm (M t u), ← map_sub]
      linarith
