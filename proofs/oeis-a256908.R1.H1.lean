import OMAReductions.R_oeis_a256908_R1

-- Step oeis-a256908.R1.H1: the off-diagonal ratio tends to zero, proved
-- unconditionally in the merged reduction as first_hypothesis.
-- Credit: @chenran818

theorem OMA.solution : OMA.R_oeis_a256908_R1.H1 :=
  OMA.R_oeis_a256908_R1.first_hypothesis
