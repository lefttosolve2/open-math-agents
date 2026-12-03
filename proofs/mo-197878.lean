import OMAStatements.S_mo_197878

theorem OMA.solution : type_of% @OMA.S_mo_197878.main := by
  intro L r hr hL
  refine ⟨fun x hx => ?_, fun y hy hball => ?_⟩
  · refine ⟨max r (min x (L - r)), ⟨?_, ?_⟩, ?_, ?_⟩
    · exact le_trans hr (le_max_left _ _)
    · exact max_le (by linarith) (le_trans (min_le_right _ _) (by linarith))
    · rw [Real.closedBall_eq_Icc]
      intro z hz
      obtain ⟨hz1, hz2⟩ := hz
      constructor
      · have : r ≤ max r (min x (L - r)) := le_max_left _ _
        linarith
      · have : max r (min x (L - r)) ≤ L - r :=
          max_le (by linarith) (min_le_right _ _)
        linarith
    · rw [Real.dist_eq, abs_le]
      obtain ⟨hx1, hx2⟩ := hx
      constructor
      · have : max r (min x (L - r)) ≤ max r x := max_le_max le_rfl (min_le_left _ _)
        have : max r x ≤ x + r := max_le (by linarith) (by linarith)
        linarith
      · have h1 : min x (L - r) ≤ max r (min x (L - r)) := le_max_right _ _
        rcases le_total x (L - r) with h | h
        · rw [min_eq_left h] at h1 ⊢; linarith
        · rw [min_eq_right h] at h1 ⊢; linarith
  · have hmem : y - r ∈ Metric.closedBall y r := by
      rw [Metric.mem_closedBall, Real.dist_eq]
      rw [show y - r - y = -r by ring, abs_neg, abs_of_nonneg hr]
    have := (hball hmem).1
    rw [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg hy.1]
    linarith
