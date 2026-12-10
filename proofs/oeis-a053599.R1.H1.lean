import OMAReductions.R_oeis_a053599_R1

/-! Step `oeis-a053599.R1.H1`: `b 0 = 0`.  The set `bset 0` is the powerset of the empty
interval filtered by `raised`, and `raised` needs two distinct members, so it is empty. -/

theorem OMA.solution : OMA.R_oeis_a053599_R1.H1 := by
  unfold OMA.R_oeis_a053599_R1.H1 OMA.S_oeis_a053599.b
  have h : OMA.S_oeis_a053599.bset 0 = ∅ := by
    simp [OMA.S_oeis_a053599.bset, OMA.S_oeis_a053599.raised]
  rw [h]
  simp