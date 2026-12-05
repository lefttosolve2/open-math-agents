import OMAReductions.R_mo_368446_R1

-- Step mo-368446.R1.H1: hypothesis H1 of reduction mo-368446.R1
-- Credit: @Whiteoak789
-- H1 := ∀ n d : ℕ, 0<d → d∈feasible n d

-- Method: the reduction file itself already proves this hypothesis as `first_hypothesis`.

theorem OMA.solution : OMA.R_mo_368446_R1.H1 :=
  OMA.R_mo_368446_R1.first_hypothesis

