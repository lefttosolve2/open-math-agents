import OMAReductions.R_oeis_a254573_R1

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_oeis_a254573_R1.H2 := by
  intro n hn
  have hmem := hn
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
