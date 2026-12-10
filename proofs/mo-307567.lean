import OMAStatements.S_mo_307567

theorem OMA.solution : type_of% @OMA.S_mo_307567.main := by
  intro ε a b c hε hε3 hc h1 h2 h3
  nlinarith [mul_nonneg (sub_nonneg.2 hc) (sub_nonneg.2 hε3), mul_pos hε hε,
    mul_le_mul_of_nonneg_left h1 hε.le, mul_le_mul_of_nonneg_left h2 hε.le]
