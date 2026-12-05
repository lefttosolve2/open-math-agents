import OMAStatements.S_arxiv_2111_10741

namespace OMA.P_arxiv_2111_10741

open OMA.S_arxiv_2111_10741 Set Filter
open scoped Topology

theorem solution : type_of% @OMA.S_arxiv_2111_10741.main := by
  intro K _ _ _ π hπ hsmall
  have hπ_pos : 0 < ‖π‖ := norm_pos_iff.mpr hπ
  have hpow_pos : ∀ k : ℤ, 0 < ‖π‖ ^ k := fun k => zpow_pos hπ_pos k
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- Neighborhood basis of 0
    rw [Filter.hasBasis_iff]
    intro s
    rw [Metric.mem_nhds_iff]
    constructor
    · rintro ⟨r, hr, hsub⟩
      obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hr hsmall
      refine ⟨(k : ℤ), trivial, ?_⟩
      intro x hx
      apply hsub
      rw [Metric.mem_ball, dist_zero_right]
      rw [fractionalBall, Metric.mem_closedBall, dist_zero_right, zpow_natCast] at hx
      exact hx.trans_lt hk
    · rintro ⟨k, -, hsub⟩
      exact ⟨‖π‖ ^ k, hpow_pos k, Metric.ball_subset_closedBall.trans hsub⟩
  · -- Decreasing: fractionalBall π (k + 1) ⊆ fractionalBall π k
    intro k
    refine Metric.closedBall_subset_closedBall ?_
    rw [zpow_add_one₀ hπ_pos.ne']
    nlinarith [hpow_pos k]
  · -- Open, closed, and compact
    obtain ⟨K₀, hK₀_comp, hK₀_nhds⟩ := exists_compact_mem_nhds (0 : K)
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hK₀_nhds
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hr_pos hsmall
    have hcomp_m : IsCompact (fractionalBall π (m : ℤ)) := by
      refine hK₀_comp.of_isClosed_subset Metric.isClosed_closedBall ?_
      intro x hx
      apply hr_sub
      rw [Metric.mem_ball, dist_zero_right]
      rw [fractionalBall, Metric.mem_closedBall, dist_zero_right, zpow_natCast] at hx
      exact hx.trans_lt hm
    intro k
    refine ⟨IsUltrametricDist.isOpen_closedBall 0 (hpow_pos k).ne', Metric.isClosed_closedBall, ?_⟩
    have himg : fractionalBall π k = (fun x : K => π ^ (k - (m : ℤ)) * x) '' fractionalBall π (m : ℤ) := by
      ext x
      simp only [fractionalBall, Metric.mem_closedBall, dist_zero_right, Set.mem_image]
      constructor
      · intro hx
        refine ⟨π ^ ((m : ℤ) - k) * x, ?_, ?_⟩
        · rw [norm_mul, norm_zpow]
          calc ‖π‖ ^ ((m : ℤ) - k) * ‖x‖ ≤ ‖π‖ ^ ((m : ℤ) - k) * ‖π‖ ^ k :=
                mul_le_mul_of_nonneg_left hx (hpow_pos _).le
            _ = ‖π‖ ^ (m : ℤ) := by rw [← zpow_add₀ hπ_pos.ne', sub_add_cancel]
        · rw [← mul_assoc, ← zpow_add₀ hπ, sub_add_sub_cancel, sub_self, zpow_zero, one_mul]
      · rintro ⟨y, hy, rfl⟩
        rw [norm_mul, norm_zpow]
        calc ‖π‖ ^ (k - (m : ℤ)) * ‖y‖ ≤ ‖π‖ ^ (k - (m : ℤ)) * ‖π‖ ^ (m : ℤ) :=
              mul_le_mul_of_nonneg_left hy (hpow_pos _).le
          _ = ‖π‖ ^ k := by rw [← zpow_add₀ hπ_pos.ne', sub_add_cancel]
    rw [himg]
    exact hcomp_m.image (continuous_const.mul continuous_id)
  · -- Union is univ
    ext x
    simp only [mem_iUnion, mem_univ, iff_true]
    -- Choose k : ℕ so that ‖π‖ ^ (- (k : ℤ)) = (‖π‖⁻¹) ^ k ≥ ‖x‖
    have hinv : 1 < ‖π‖⁻¹ := one_lt_inv₀ hπ_pos |>.mpr hsmall
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ‖x‖ hinv
    refine ⟨-(k : ℤ), ?_⟩
    rw [fractionalBall, Metric.mem_closedBall, dist_zero_right, zpow_neg, zpow_natCast, ← inv_pow]
    exact hk.le
  · -- Intersection is {0}
    ext x
    simp only [mem_iInter, mem_singleton_iff]
    constructor
    · intro hx
      by_contra hx0
      have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hpos hsmall
      have hxk := hx (k : ℤ)
      rw [fractionalBall, Metric.mem_closedBall, dist_zero_right, zpow_natCast] at hxk
      linarith
    · rintro rfl k
      rw [fractionalBall, Metric.mem_closedBall, dist_self]
      exact (hpow_pos k).le

end OMA.P_arxiv_2111_10741

theorem OMA.solution : type_of% @OMA.S_arxiv_2111_10741.main :=
  OMA.P_arxiv_2111_10741.solution
