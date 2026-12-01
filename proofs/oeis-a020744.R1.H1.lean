import OMAReductions.R_oeis_a020744_R1

-- Step oeis-a020744.R1.H1: the Pisot sequence T(8,10) is tSeq n = 8 + 2*n.
-- The merged reduction proves this by two-step induction as `closedForm`.
theorem OMA.solution : OMA.R_oeis_a020744_R1.H1 := OMA.R_oeis_a020744_R1.closedForm
