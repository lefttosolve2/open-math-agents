import OMAStatements.S_mo_307567

-- The asserted affine separation inequalities contradict epsilon ≤ 1/3.
theorem OMA.solution : type_of% @OMA.S_mo_307567.main := by
  intro ε a b c hε hbound hc ha hb hs
  have hsum : (1 + ε) * (a + b) ≤ 2 * (1 - c) := by
    nlinarith [ha, hb]
  by_cases hab : 0 ≤ a + b
  · have hfactor : 0 ≤ (1 - 3 * ε) * (a + b) :=
      mul_nonneg (by linarith) hab
    nlinarith
  · have hneg : 2 * ε * (a + b) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    nlinarith


