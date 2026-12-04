import OMAReductions.R_mo_214595_R3

-- Step mo-214595.R3.H1: hypothesis H1 of reduction mo-214595.R3
-- The reduction file already proves this hypothesis as `sieve_sound`.

theorem OMA.solution : OMA.R_mo_214595_R3.H1 := by
  exact OMA.R_mo_214595_R3.sieve_sound
