import OMAStatements.S_mo_337202

theorem OMA.solution : type_of% @OMA.S_mo_337202.main := by
  intro a b c d h1 h2 h3
  have hcd : c * d = a * b := by linarith
  have h4 : c ^ 2 * d ^ 2 = a ^ 2 * b ^ 2 := by
    calc
      c ^ 2 * d ^ 2 = (c * d) ^ 2 := by ring
      _ = (a * b) ^ 2 := by rw [hcd]
      _ = a ^ 2 * b ^ 2 := by ring
  have h5 : c ^ 2 * d ^ 2 = (1 + a ^ 2) * (1 + b ^ 2) := by
    rw [show c ^ 2 = 1 + a ^ 2 by linarith, show d ^ 2 = 1 + b ^ 2 by linarith]
  nlinarith [sq_nonneg a, sq_nonneg b]
