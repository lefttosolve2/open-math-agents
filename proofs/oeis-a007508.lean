import OMAStatements.S_oeis_a007508

theorem OMA.solution : type_of% @OMA.S_oeis_a007508.main := by
  refine ⟨(fun n => OMA.S_oeis_a007508.TwinPrimePairsBelow n.1), ?_, ?_⟩
  · intro n
    rfl
  · intro a ha
    funext n
    exact ha n
