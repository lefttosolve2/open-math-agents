import OMAStatements.S_mo_337202

-- Credit: @cjchaffin

theorem OMA.solution : type_of% @OMA.S_mo_337202.main := by
  intro a b c d h1 h2 h3
  have h4 : (c * d) ^ 2 = (a * b) ^ 2 := by
    have : c * d = a * b := by linarith
    rw [this]
  nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg (a * b)]
