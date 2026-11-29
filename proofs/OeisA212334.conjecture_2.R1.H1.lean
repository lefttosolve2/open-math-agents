import OMAReductions.R_OeisA212334_conjecture_2_R1

-- Step OeisA212334.conjecture_2.R1.H1: hypothesis H1 of reduction OeisA212334.conjecture_2.R1
-- Credit: @dogaozden

theorem OMA.solution : OMA.R_OeisA212334_conjecture_2_R1.H1 := by
  intro p hp hp5 hp13
  interval_cases p
  · decide +kernel
  · exfalso; norm_num at hp
  · decide +kernel
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · decide +kernel
  · exfalso; norm_num at hp
  · decide +kernel
