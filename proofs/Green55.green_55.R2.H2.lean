import OMAReductions.R_Green55_green_55_R2

theorem OMA.solution : OMA.R_Green55_green_55_R2.H2 := by
  intro p n hp
  change Fintype.card (Fin n → ZMod p) = p ^ n
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
