import OMAStatements.S_mo_146434

theorem OMA.solution : type_of% @OMA.S_mo_146434.main := by
  intro x y hx hy
  rw [Real.sqrt_le_left (by linarith)]
  nlinarith [sq_nonneg (x - y)]
