import OMAReductions.R_oeis_a262526_R1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_oeis_a262526_R1.H1 := by
  intro a ha hsmall k hak hk
  have hmem := ha
  simp [OMA.S_oeis_a262526.aData] at hmem
  have ha' : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by omega
  rcases ha' with rfl | rfl | rfl | rfl <;> interval_cases k <;> first | decide | omega
