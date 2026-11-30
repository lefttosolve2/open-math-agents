import OMAStatements.S_mo_381382

theorem OMA.solution : type_of% @OMA.S_mo_381382.main := by
  intro t s ht
  dsimp
  have h1 : 1 + t ^ 2 ≠ 0 := by positivity
  have h2 : 1 + t ≠ 0 := by linarith
  constructor
  · field_simp
  constructor
  · field_simp
    <;> ring
  · ring