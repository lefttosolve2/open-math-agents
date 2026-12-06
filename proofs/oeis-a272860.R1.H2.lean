import OMAReductions.R_oeis_a272860_R1

-- Step oeis-a272860.R1.H2: hypothesis H2 of reduction oeis-a272860.R1
-- Credit: @JJYYY-JJY
-- H2: below 16384, two decompositions of the same total have the same first prime.
--
-- Proof: the reduction file already proves `unique_decomposition` for every total (its
-- `tiny_unique` and `collision_short` lemmas cover the range); H2 is its first component.
-- Thanks to @John2305, whose note on this step pointed this out.

open OMA.R_oeis_a272860_R1 in
theorem OMA.solution : OMA.R_oeis_a272860_R1.H2 := by
  intro total first second left right _ one two
  exact (unique_decomposition one two).1
