import OMAReductions.R_oeis_a236456_R1

-- Step oeis-a236456.R1.H1: hypothesis H1 of reduction oeis-a236456.R1
-- The two bounds on n are incompatible, so there is nothing to check.

theorem OMA.solution : OMA.R_oeis_a236456_R1.H1 := by
  intro n h1 h2
  exfalso
  omega
