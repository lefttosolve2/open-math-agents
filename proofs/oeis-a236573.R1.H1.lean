import OMAReductions.R_oeis_a236573_R1

-- Step oeis-a236573.R1.H1: hypothesis H1 of reduction oeis-a236573.R1

/-! RESEARCH ATTEMPT (local). The hypothesis is vacuous: no natural number satisfies both n <= 100 and 712 < n. -/

theorem OMA.solution : OMA.R_oeis_a236573_R1.H1 := by
  intro n h1 h2
  exact absurd (lt_of_lt_of_le h2 h1) (by norm_num)
