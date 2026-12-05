import OMAReductions.R_oeis_a354532_R1_H1_R1

-- Step oeis-a354532.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a354532.R1.H1.R1
-- Credit: @markgoho

theorem OMA.solution : OMA.R_oeis_a354532_R1_H1_R1.H1 := by
  intro k hodd h3 hk _
  obtain ⟨t, rfl⟩ := hodd
  omega
