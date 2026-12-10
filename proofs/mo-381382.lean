import OMAStatements.S_mo_381382

theorem OMA.solution : type_of% @OMA.S_mo_381382.main := by
  intro t s ht
  dsimp only
  have h1 : 1 + t^2 ≠ 0 := by positivity
  have h2 : (1 + t)^2 ≠ 0 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · field_simp
  · field_simp
    ring
  · field_simp
    ring
