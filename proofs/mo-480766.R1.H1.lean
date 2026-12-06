import OMAReductions.R_mo_480766_R1

-- Step mo-480766.R1.H1
/-! Direct evaluation: `1 - 1 + 1 + 1 = 2 ≠ 0` and `0 - 1 + 0 + 1 = 0`. -/

theorem OMA.solution : OMA.R_mo_480766_R1.H1 := by
  unfold OMA.R_mo_480766_R1.H1
  decide
