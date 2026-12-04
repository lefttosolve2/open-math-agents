import OMAReductions.R_Green85_green_85_R1_H1_R1

/-! The grid cardinality equals the sum of its row cardinalities. -/

theorem OMA.solution : OMA.R_Green85_green_85_R1_H1_R1.H2 := by
  exact OMA.R_Green85_green_85_R1.D6Grid.grid_card_eq_rows
