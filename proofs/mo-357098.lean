import OMAStatements.S_mo_357098

theorem OMA.solution : type_of% @OMA.S_mo_357098.main :=
  fun _ _ _ χ ψ hχ hψ => by
    have h := gaussSum_mul_gaussSum_eq_card hχ hψ
    simpa using h
