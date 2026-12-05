import OMAStatements.S_arxiv_2111_10741

open Set Filter Metric
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_arxiv_2111_10741.main := by
  intro K _ _ _ π hπ hsmall
  have hp : 0 < ‖π‖ := norm_pos_iff.mpr hπ
  have : ProperSpace K := ProperSpace.of_locallyCompactSpace K
  have hpos : ∀ k : ℤ, 0 < ‖π‖ ^ k := fun k => zpow_pos hp k
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine Metric.nhds_basis_closedBall.to_hasBasis ?_ ?_
    · intro ε hε
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε hsmall
      refine ⟨(n : ℤ), trivial, closedBall_subset_closedBall ?_⟩
      rw [zpow_natCast]; exact hn.le
    · intro k _
      exact ⟨‖π‖ ^ k, hpos k, subset_rfl⟩
  · intro k
    apply closedBall_subset_closedBall
    rw [zpow_add₀ hp.ne', zpow_one]
    exact mul_le_of_le_one_right (hpos k).le hsmall.le
  · intro k
    exact ⟨IsUltrametricDist.isOpen_closedBall _ (hpos k).ne', isClosed_closedBall,
      isCompact_closedBall _ _⟩
  · apply eq_univ_of_forall
    intro x
    simp only [mem_iUnion, OMA.S_arxiv_2111_10741.fractionalBall, mem_closedBall, dist_zero_right]
    by_cases hx : x = 0
    · exact ⟨0, by simp [hx]⟩
    · have hxp : 0 < ‖x‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hx)
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hxp hsmall
      refine ⟨-(n : ℤ), ?_⟩
      rw [zpow_neg, zpow_natCast]
      have := (lt_inv_comm₀ (pow_pos hp n) (norm_pos_iff.mpr hx)).mp hn
      exact this.le
  · apply eq_singleton_iff_unique_mem.mpr
    refine ⟨?_, ?_⟩
    · simp only [mem_iInter, OMA.S_arxiv_2111_10741.fractionalBall, mem_closedBall, dist_self]
      exact fun k => (hpos k).le
    · intro x hx
      simp only [mem_iInter, OMA.S_arxiv_2111_10741.fractionalBall, mem_closedBall,
        dist_zero_right] at hx
      by_contra hne
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.mpr hne) hsmall
      have := hx n
      rw [zpow_natCast] at this
      linarith
