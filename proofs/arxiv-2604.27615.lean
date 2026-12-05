import OMAStatements.S_arxiv_2604_27615

namespace OMA.P_arxiv_2604_27615

open OMA.S_arxiv_2604_27615 Set Metric

theorem solution : type_of% @OMA.S_arxiv_2604_27615.main := by
  intro Y _ J A B flow hflow hJ hA hB hdisj
  have hB_closed : IsClosed B := hB.isClosed
  have hU_open : IsOpen (flow ⁻¹' Bᶜ) := hB_closed.isOpen_compl.preimage hflow
  have hJA_sub : J ×ˢ A ⊆ flow ⁻¹' Bᶜ := by
    rintro ⟨t, a⟩ ⟨ht, ha⟩
    simp only [Set.mem_preimage, Set.mem_compl_iff]
    exact Set.disjoint_left.mp (hdisj t ht) ⟨a, ha, rfl⟩
  have hJA_compact : IsCompact (J ×ˢ A) := hJ.prod hA
  -- For each p ∈ J × A, pick r p > 0 with ball p (2 * r p) ⊆ flow ⁻¹' Bᶜ
  have hex : ∀ p : J ×ˢ A, ∃ r : ℝ, 0 < r ∧ Metric.ball p.1 (2 * r) ⊆ flow ⁻¹' Bᶜ := by
    intro ⟨p, hp⟩
    obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.mp hU_open p (hJA_sub hp)
    exact ⟨R / 2, half_pos hR, by simpa [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using hball⟩
  choose r hr_pos hr_sub using hex
  obtain ⟨F, hF_cov⟩ := hJA_compact.elim_finite_subcover
    (fun p : J ×ˢ A => Metric.ball p.1 (r p))
    (fun p => Metric.isOpen_ball)
    (fun p hp => Set.mem_iUnion.mpr ⟨⟨p, hp⟩, Metric.mem_ball_self (hr_pos ⟨p, hp⟩)⟩)
  by_cases hF_empty : F = ∅
  · refine ⟨1, zero_lt_one, fun A' _ hdist t ht => ?_⟩
    rw [Set.disjoint_left]
    rintro y ⟨a', ha', rfl⟩
    have hlt_top : hausdorffEDist A' A < ⊤ := hdist.trans ENNReal.ofReal_lt_top
    have hA_ne : A.Nonempty := by
      by_contra hA_empty
      rw [Set.not_nonempty_iff_eq_empty] at hA_empty
      rw [hA_empty, hausdorffEDist_empty ⟨a', ha'⟩] at hlt_top
      exact lt_irrefl _ hlt_top
    obtain ⟨a, ha⟩ := hA_ne
    have hcov := hF_cov (⟨ht, ha⟩ : (t, a) ∈ J ×ˢ A)
    rw [hF_empty] at hcov
    simp at hcov
  · have hF_ne : F.Nonempty := Finset.nonempty_iff_ne_empty.mpr hF_empty
    let δ : ℝ := F.inf' hF_ne r
    have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hF_ne).mpr fun p _ => hr_pos p
    refine ⟨δ, hδ_pos, fun A' _ hdist t ht => ?_⟩
    rw [Set.disjoint_left]
    rintro y ⟨a', ha', rfl⟩ hyB
    obtain ⟨a, haA, hda⟩ := exists_edist_lt_of_hausdorffEDist_lt ha' hdist
    have hda_real : dist a' a < δ := by
      rw [edist_dist] at hda
      exact (ENNReal.ofReal_lt_ofReal_iff hδ_pos).mp hda
    have hcov := hF_cov (⟨ht, haA⟩ : (t, a) ∈ J ×ˢ A)
    simp only [Set.mem_iUnion] at hcov
    obtain ⟨p, hpF, hp_ball⟩ := hcov
    have hδ_le : δ ≤ r p := Finset.inf'_le r hpF
    have hdist_ta : dist (t, a') p.1 < 2 * r p := by
      have h1 : dist (t, a') (t, a) = dist a' a := by
        simp [Prod.dist_eq]
      calc dist (t, a') p.1 ≤ dist (t, a') (t, a) + dist (t, a) p.1 := dist_triangle _ _ _
        _ = dist a' a + dist (t, a) p.1 := by rw [h1]
        _ < δ + r p := add_lt_add hda_real hp_ball
        _ ≤ r p + r p := by linarith
        _ = 2 * r p := by ring
    exact hr_sub p hdist_ta hyB

end OMA.P_arxiv_2604_27615

theorem OMA.solution : type_of% @OMA.S_arxiv_2604_27615.main :=
  OMA.P_arxiv_2604_27615.solution
