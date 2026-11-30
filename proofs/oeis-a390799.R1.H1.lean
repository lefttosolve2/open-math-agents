import OMAReductions.R_oeis_a390799_R1

-- Credit: @dogaozden

open OMA.S_oeis_a390799 in
theorem OMA.R_oeis_a390799_R1.H1_holds : OMA.R_oeis_a390799_R1.H1 := by
  intro n hn
  interval_cases n <;> (set_option maxRecDepth 100000 in decide +kernel)
