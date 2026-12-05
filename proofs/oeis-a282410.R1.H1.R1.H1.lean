import OMAReductions.R_oeis_a282410_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a282410_R1_H1_R1.H1 := by
  intro p _ hp
  rcases hp with rfl | rfl <;> decide
