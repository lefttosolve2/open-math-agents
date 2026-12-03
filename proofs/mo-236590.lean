import OMAStatements.S_mo_236590

theorem OMA.solution : type_of% @OMA.S_mo_236590.main := by
  intro K _ c₀ c₁ c₂ c₃ u v hu
  have hu4 : u ^ 4 ≠ 0 := pow_ne_zero 4 hu
  constructor
  · intro h
    have h1 := congrArg (fun t => t * u ^ 4) h
    field_simp [hu] at h1
    linear_combination h1
  · intro h
    field_simp [hu]
    linear_combination h
