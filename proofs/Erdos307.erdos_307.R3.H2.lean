import OMAReductions.R_Erdos307_erdos_307_R3

-- Step Erdos307.erdos_307.R3.H2
/-! This hypothesis is proved in its own reduction file `reductions/Erdos307.erdos_307.R3.lean` as `bounded_denominator_gap`; the step cites that proof. -/

theorem OMA.solution : OMA.R_Erdos307_erdos_307_R3.H2 := by
  exact OMA.R_Erdos307_erdos_307_R3.bounded_denominator_gap
