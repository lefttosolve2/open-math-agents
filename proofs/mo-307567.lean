import OMAStatements.S_mo_307567

theorem OMA.solution : type_of% @OMA.S_mo_307567.main := by
  intro ε a b c hε hε3 hc h1 h2 h3
  have hab : (a + b) * (1 + ε) ≤ 2 - 2 * c := by nlinarith
  have key : 2 * ε * (a + b) * (1 + ε) ≤ 2 * ε * (2 - 2 * c) := by nlinarith
  nlinarith [mul_nonneg (sub_nonneg.mpr hc) (by linarith : (0:ℝ) ≤ 1 - 3 * ε)]
