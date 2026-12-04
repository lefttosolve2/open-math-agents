import OMAStatements.S_arxiv_2111_10741
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2111_10741.main := by
  intro K _ _ _ π hπ hsmall
  have hc : 0 < ‖π‖ := norm_pos_iff.mpr hπ
  have hpos : ∀ k : ℤ, 0 < ‖π‖ ^ k := fun k => zpow_pos hc k
  haveI : ProperSpace K := ProperSpace.of_locallyCompactSpace K
  simp only [OMA.S_arxiv_2111_10741.fractionalBall]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- basis
    refine Metric.nhds_basis_closedBall.to_hasBasis ?_ ?_
    · intro ε hε
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε hsmall
      refine ⟨(n : ℤ), trivial, ?_⟩
      apply Metric.closedBall_subset_closedBall
      rw [zpow_natCast]
      exact hn.le
    · intro k _
      exact ⟨‖π‖ ^ k, hpos k, subset_rfl⟩
  · -- decreasing
    intro k
    apply Metric.closedBall_subset_closedBall
    rw [zpow_add_one₀ (ne_of_gt hc)]
    exact mul_le_of_le_one_right (hpos k).le hsmall.le
  · -- open, closed, compact
    intro k
    exact ⟨IsUltrametricDist.isOpen_closedBall (0 : K) (ne_of_gt (hpos k)),
      Metric.isClosed_closedBall, isCompact_closedBall (0 : K) _⟩
  · -- union
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ‖x‖ ((one_lt_inv₀ hc).2 hsmall)
    refine Set.mem_iUnion.mpr ⟨-(n : ℤ), ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, zpow_neg, zpow_natCast, ← inv_pow]
    exact hn.le
  · -- intersection
    ext x
    simp only [Set.mem_iInter, Set.mem_singleton_iff, Metric.mem_closedBall, dist_zero_right]
    constructor
    · intro h
      by_contra hx
      have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hxpos hsmall
      have h1 := h (n : ℤ)
      rw [zpow_natCast] at h1
      exact absurd h1 (not_le.mpr hn)
    · intro hx k
      rw [hx, norm_zero]
      exact (hpos k).le
