import OMAStatements.S_mo_337202
theorem OMA.solution : type_of% @OMA.S_mo_337202.main := fun a b c d hc hd h => by
  have h4 : c^2*d^2 = a^2*b^2 := by rw [← mul_pow, ← mul_pow, show c*d = a*b by linarith]
  rw [show c^2 = 1 + a^2 by linarith, show d^2 = 1 + b^2 by linarith] at h4
  nlinarith [sq_nonneg a, sq_nonneg b]
