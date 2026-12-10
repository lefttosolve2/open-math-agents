import OMAReductions.R_oeis_a053599_R1

/-! Step `oeis-a053599.R1.H2`: `b 1 = 0`.  The interval `Icc 1 1` is `{1}`, whose powerset is
`{∅, {1}}`; `raised` requires two distinct members with `m < L`, so neither qualifies. -/

theorem OMA.solution : OMA.R_oeis_a053599_R1.H2 := by
  unfold OMA.R_oeis_a053599_R1.H2 OMA.S_oeis_a053599.b
  have h : OMA.S_oeis_a053599.bset 1 = ∅ := by
    simp [OMA.S_oeis_a053599.bset, OMA.S_oeis_a053599.raised]
  rw [h]
  simp