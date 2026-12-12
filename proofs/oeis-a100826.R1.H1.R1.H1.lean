import OMAReductions.R_oeis_a100826_R1_H1_R1

-- Credit: @DoyeonKim3604
-- The quantitative central-binomial argument is already proved in this
-- batch's reduction. Register the dyadic estimate as its first closed step.
-- The short-gap estimate and the independent density problem remain open.
theorem OMA.solution : OMA.R_oeis_a100826_R1_H1_R1.H1 :=
  OMA.R_oeis_a100826_R1_H1_R1.dyadic_bound
