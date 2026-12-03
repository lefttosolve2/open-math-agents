import OMAStatements.S_arxiv_2111_10741

open OMA.S_arxiv_2111_10741 Set Filter Metric
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_arxiv_2111_10741.main := by
  intro K _ _ _ π hπ hs
  have hp : 0 < ‖π‖ := norm_pos_iff.mpr hπ
  letI : ProperSpace K := ProperSpace.of_locallyCompactSpace K
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun U => ?_⟩
    constructor
    · intro hU
      obtain ⟨n,_,hn⟩ := (nhds_basis_closedBall_pow hp hs (x := (0 : K))).mem_iff.mp hU
      exact ⟨(n : ℤ), trivial, by simpa [fractionalBall] using hn⟩
    · rintro ⟨n,_,hn⟩
      exact mem_of_superset (closedBall_mem_nhds _ (zpow_pos hp n)) hn
  · intro k
    apply closedBall_subset_closedBall
    rw [zpow_add₀ hp.ne', zpow_one]
    exact mul_le_of_le_one_right (zpow_nonneg hp.le _) hs.le
  · intro k
    exact ⟨IsUltrametricDist.isOpen_closedBall _ (zpow_pos hp k).ne',
      isClosed_closedBall, isCompact_closedBall _ _⟩
  · apply eq_univ_of_forall
    intro x
    have hlarge : Tendsto (fun n : ℕ => (‖π‖⁻¹)^n) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt ((one_lt_inv₀ hp).mpr hs)
    obtain ⟨n,hn⟩ := (tendsto_atTop.mp hlarge ‖x‖).exists
    refine mem_iUnion.mpr ⟨-(n : ℤ), ?_⟩
    simpa [fractionalBall, Metric.mem_closedBall, dist_zero_right, zpow_neg, inv_pow] using hn
  · ext x
    constructor
    · intro hx
      by_contra hne
      have hx' : 0 < ‖x‖ := norm_pos_iff.mpr hne
      obtain ⟨n,hn⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one hp.le hs).eventually_lt_const hx').exists
      have h := mem_iInter.mp hx (n : ℤ)
      exact hn.not_ge (by simpa [fractionalBall, Metric.mem_closedBall, dist_zero_right] using h)
    · rintro rfl
      exact mem_iInter.mpr fun n => mem_closedBall_self (zpow_nonneg hp.le n)
