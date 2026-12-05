import OMAReductions.R_Green85_green_85_R1_H1_R1

-- Step Green85.green_85.R1.H1.R1.H2: hypothesis H2 of reduction Green85.green_85.R1.H1.R1
-- Credit: @Asynonymous
-- The cardinality identity is proved in the parent reduction as D6Grid.grid_card_eq_rows.

theorem OMA.solution : OMA.R_Green85_green_85_R1_H1_R1.H2 := by
  intro N S hS
  exact OMA.R_Green85_green_85_R1.D6Grid.grid_card_eq_rows N S hS
