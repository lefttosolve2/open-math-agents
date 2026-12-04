import OMAReductions.R_oeis_a024206_R3

-- Step oeis-a024206.R3.H1: hypothesis H1 of reduction oeis-a024206.R3
-- Credit: @sdphadke

-- H1 is already proved inside its own merged reduction file
-- (reductions/oeis-a024206.R3.lean, PR #134498):
-- theorem finite_check : H1, a finite case check over the seven primes p <= 17.
-- This step only re-exports that proof.

theorem OMA.solution : OMA.R_oeis_a024206_R3.H1 :=
  OMA.R_oeis_a024206_R3.finite_check
