import OMAReductions.R_mo_180238_R1

-- Step mo-180238.R1.H1: hypothesis H1 of reduction mo-180238.R1
-- Credit: @shayan621993
-- The support of M lies in Spec R, so its Krull dimension is at most that of R
-- (Module.supportDim_le_ringKrullDim in Mathlib).

theorem OMA.solution : OMA.R_mo_180238_R1.H1 := by
  intro R _ _ _ M _ _ _ _
  exact Module.supportDim_le_ringKrullDim R M
