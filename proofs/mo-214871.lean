import OMAStatements.S_mo_214871

theorem OMA.solution : type_of% @OMA.S_mo_214871.main := by
  constructor
  · intro x₁ x₂ y₁ y₂ hx hy
    by_cases h : x₁*y₁+x₂*y₂ ≤ 0
    · left; nlinarith
    · right; nlinarith
  · intro m hm
    norm_num
    linarith