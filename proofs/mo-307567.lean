import OMAStatements.S_mo_307567

theorem OMA.solution : type_of% @OMA.S_mo_307567.main := by
  intro ε a b c hε hε' hc h₁ h₂ h₃
  have hs : 0 ≤ a + b := by
    by_contra h
    have hm := mul_nonpos_of_nonneg_of_nonpos
      (show 0 ≤ 2 * ε by linarith) (le_of_not_ge h)
    nlinarith
  have hm := mul_nonneg hs (show 0 ≤ 1 - 3 * ε by linarith)
  nlinarith
