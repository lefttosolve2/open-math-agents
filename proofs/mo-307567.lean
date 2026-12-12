import OMAStatements.S_mo_307567

theorem OMA.solution : type_of% @OMA.S_mo_307567.main := by
  intro ε a b c he hu h0 h1 h2 h3
  have ha := mul_nonneg (show 0 ≤ 2 * ε by linarith)
    (show 0 ≤ 2 - ((1 + ε) * (a + b) + 2 * c) by nlinarith)
  have hb := mul_nonneg (show 0 ≤ 1 + ε by linarith)
    (show 0 ≤ 2 * ε * (a + b) + c - 2 by linarith)
  have hc := mul_nonneg (show 0 ≤ 1 - 3 * ε by linarith)
    (show 0 ≤ 1 - c by linarith)
  nlinarith [ha, hb, hc]