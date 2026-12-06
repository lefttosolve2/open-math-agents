import OMAStatements.S_mo_298209

theorem OMA.solution : type_of% @OMA.S_mo_298209.main := fun t a b w hw hw' hab => by
  have := sub_ne_zero.2 hab
  have : 0 < 1 - w := by linarith
  have : 0 < w * (1 - w) * (a - b) ^ 2 / 2 := by positivity
  exact ⟨by ring, by linarith⟩
