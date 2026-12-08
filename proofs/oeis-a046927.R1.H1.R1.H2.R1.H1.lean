import OMAReductions.R_oeis_a046927_R1_H1_R1_H2_R1
-- Step oeis-a046927.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a046927.R1.H1.R1.H2.R1
-- Credit: reduction and witnesses by its author; step file by adammcarter.
-- The reduction file already checks every odd n with 5000 < n <= 5150 against explicit primes
-- p, q with n = p + 2q, in its public theorem H1_holds. This file records that as the step proof.
theorem OMA.solution : OMA.R_oeis_a046927_R1_H1_R1_H2_R1.H1 :=
  OMA.R_oeis_a046927_R1_H1_R1_H2_R1.H1_holds
