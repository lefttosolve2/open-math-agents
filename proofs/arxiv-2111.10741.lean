import OMAStatements.S_arxiv_2111_10741

open Set Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_arxiv_2111_10741.main := by
  intro K _ _ _ π hπ hsmall
  have hpos : 0 < ‖π‖ := norm_pos_iff.mpr hπ
  have hpow_tendsto : Tendsto (fun n : ℕ => ‖π‖ ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hpos.le hsmall
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- Neighborhood basis
    refine Metric.nhds_basis_closedBall.to_hasBasis ?_ ?_
    · intro ε hε
      have hev := (Metric.tendsto_atTop.mp hpow_tendsto) ε hε
      rcases hev with ⟨n, hn⟩
      refine ⟨(n : ℤ), trivial, ?_⟩
      refine Metric.closedBall_subset_closedBall ?_
      have hlt : ‖π‖ ^ n < ε := by
        have h := hn n le_rfl
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg hpos.le n)] at h
        exact h
      simpa using hlt.le
    · intro k _
      exact ⟨‖π‖ ^ k, zpow_pos hpos k, Subset.rfl⟩
  · -- Decreasing
    intro k
    refine Metric.closedBall_subset_closedBall ?_
    rw [zpow_add_one₀ hpos.ne']
    have hzk : 0 < ‖π‖ ^ k := zpow_pos hpos k
    nlinarith
  · -- Open, closed, compact
    intro k
    refine ⟨IsUltrametricDist.isOpen_closedBall 0 (zpow_pos hpos k).ne',
      Metric.isClosed_closedBall, ?_⟩
    obtain ⟨C, hC_comp, hC_nhds⟩ := exists_compact_mem_nhds (0 : K)
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hC_nhds
    have hball_comp : IsCompact (Metric.closedBall (0 : K) (r / 2)) := by
      refine hC_comp.of_isClosed_subset Metric.isClosed_closedBall ?_
      exact (Metric.closedBall_subset_ball (by linarith)).trans hr_sub
    have hdiv_pos : 0 < (r / 2) / (‖π‖ ^ k) := div_pos (half_pos hr_pos) (zpow_pos hpos k)
    obtain ⟨n, hn⟩ := (Metric.tendsto_atTop.mp hpow_tendsto) _ hdiv_pos
    have hlt : ‖π‖ ^ n < (r / 2) / (‖π‖ ^ k) := by
      have h := hn n le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg hpos.le n)] at h
      exact h
    have hle : ‖π‖ ^ k ≤ ‖(π ^ n)⁻¹‖ * (r / 2) := by
      rw [norm_inv, norm_pow]
      have hpn : 0 < ‖π‖ ^ n := pow_pos hpos n
      rw [inv_mul_eq_div, le_div_iff₀ hpn]
      have := (lt_div_iff₀ (zpow_pos hpos k)).mp hlt
      linarith
    have hmul_comp : IsCompact ((fun x : K => (π ^ n)⁻¹ * x) '' Metric.closedBall (0 : K) (r / 2)) :=
      hball_comp.image (continuous_const.mul continuous_id)
    refine hmul_comp.of_isClosed_subset Metric.isClosed_closedBall ?_
    intro x hx
    rw [OMA.S_arxiv_2111_10741.fractionalBall, Metric.mem_closedBall, dist_zero_right] at hx
    refine ⟨π ^ n * x, ?_, by simp [pow_ne_zero n hπ]⟩
    rw [Metric.mem_closedBall, dist_zero_right, norm_mul, norm_pow]
    have hpn : 0 < ‖π‖ ^ n := pow_pos hpos n
    have h2 : ‖π‖ ^ n * ‖π‖ ^ k ≤ r / 2 := by
      have := (lt_div_iff₀ (zpow_pos hpos k)).mp hlt
      linarith
    nlinarith
  · -- Union is univ
    ext x
    simp only [mem_iUnion, mem_univ, iff_true, OMA.S_arxiv_2111_10741.fractionalBall,
      Metric.mem_closedBall, dist_zero_right]
    by_cases hx : x = 0
    · exact ⟨0, by simp [hx]⟩
    · have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      obtain ⟨n, hn⟩ := (Metric.tendsto_atTop.mp hpow_tendsto) (‖x‖⁻¹) (inv_pos.mpr hxpos)
      have hlt : ‖π‖ ^ n < ‖x‖⁻¹ := by
        have h := hn n le_rfl
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg hpos.le n)] at h
        exact h
      refine ⟨-(n : ℤ), ?_⟩
      rw [zpow_neg, zpow_natCast]
      have hpn : 0 < ‖π‖ ^ n := pow_pos hpos n
      exact le_of_lt ((lt_inv_comm₀ hpn hxpos).mp hlt)
  · -- Intersection is {0}
    ext x
    simp only [mem_iInter, mem_singleton_iff, OMA.S_arxiv_2111_10741.fractionalBall,
      Metric.mem_closedBall, dist_zero_right]
    constructor
    · intro hx
      have hle : ‖x‖ ≤ 0 := by
        refine le_of_tendsto_of_tendsto tendsto_const_nhds hpow_tendsto ?_
        exact Eventually.of_forall fun n => by simpa using hx (n : ℤ)
      exact norm_le_zero_iff.mp hle
    · rintro rfl k
      rw [norm_zero]
      exact (zpow_pos hpos k).le
