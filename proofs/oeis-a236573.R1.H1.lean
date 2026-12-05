import OMAReductions.R_oeis_a236573_R1

/-! Vacuous: the hypotheses `n ≤ 100` and the lower bound on `n` contradict each other. -/

theorem OMA.solution : OMA.R_oeis_a236573_R1.H1 := by
  intro n h1 h2
  omega
