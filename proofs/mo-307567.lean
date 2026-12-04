import OMAStatements.S_mo_307567

theorem OMA.solution : type_of% @OMA.S_mo_307567.main := by
  intro ε a b c hε0 hε3 hc h1 h2 h3
  have hsum : (a + b) * (1 + ε) + 2 * c ≤ 2 := by linarith
  have hmul1 : 2 * ε * ((a + b) * (1 + ε) + 2 * c) ≤ 2 * ε * 2 := by nlinarith
  have hmul2 : 2 * (1 + ε) ≤ (a * (2 * ε) + b * (2 * ε) + c) * (1 + ε) := by nlinarith
  have hc' : c * (1 - 3 * ε) ≤ 1 * (1 - 3 * ε) := by nlinarith
  nlinarith
