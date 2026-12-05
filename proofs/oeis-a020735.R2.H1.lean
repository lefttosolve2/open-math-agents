import OMAReductions.R_oeis_a020735_R2

-- Step oeis-a020735.R2.H1: hypothesis H1 of the merged reduction oeis-a020735.R2.
-- Credit: @joe-salamy-2
-- H1 is the finite range 5 <= n <= 10004 (odd n).  R2 already kernel-checks it in its own
-- file, from an explicit witness table with a verified trial-division primality test
-- (theorem Tab.finite_part, 200 chunks of 50 entries), so this file records the step:
-- no sorry, no axiom, no native_decide.

theorem OMA.solution : OMA.R_oeis_a020735_R2.H1 :=
  OMA.R_oeis_a020735_R2.Tab.finite_part
