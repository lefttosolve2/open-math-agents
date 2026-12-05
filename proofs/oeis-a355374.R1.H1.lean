import OMAReductions.R_oeis_a355374_R1

-- Step oeis-a355374.R1.H1: hypothesis of reduction oeis-a355374.R1
-- Credit: @crapimge

theorem OMA.solution : OMA.R_oeis_a355374_R1.H1 := by
  exact OMA.R_oeis_a355374_R1.eventual_prime_count_for_greedy
