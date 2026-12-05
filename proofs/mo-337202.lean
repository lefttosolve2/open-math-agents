import OMAStatements.S_mo_337202

theorem OMA.solution : type_of% @OMA.S_mo_337202.main := by
  intro a b c d h1 h2 h3
  have e : (c * b - a * d) ^ 2 = (c * d - a * b) ^ 2 - (c ^ 2 - a ^ 2) * (d ^ 2 - b ^ 2) := by ring
  have h4 : c * d - a * b = 0 := by linarith
  have h5 : c ^ 2 - a ^ 2 = 1 := by linarith
  have h6 : d ^ 2 - b ^ 2 = 1 := by linarith
  rw [h4, h5, h6] at e
  nlinarith [sq_nonneg (c * b - a * d)]
