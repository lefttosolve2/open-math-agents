import OMAReductions.R_oeis_a007675_R2

theorem OMA.solution : OMA.R_oeis_a007675_R2.H1 := by
  intro q hq hq_bound p hp hp_lt
  exact OMA.R_oeis_a007675_R2.finite_check q
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hq_bound), hq⟩) p
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hp_lt, hp⟩)
