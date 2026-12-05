import OMAStatements.S_mo_194634

theorem OMA.solution : type_of% @OMA.S_mo_194634.main := by
  intro φ d c x h
  constructor
  · rw [show -d * (c * Real.exp (-φ x)) = c * (Real.exp (-φ x) * -d) by ring]
    exact h.neg.exp.const_mul c
  · ring
