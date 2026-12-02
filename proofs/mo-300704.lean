import OMAStatements.S_mo_300704

theorem OMA.solution : type_of% @OMA.S_mo_300704.main := by
  intro A _ x y
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro h
      exact (congrArg Prod.snd h).symm
    · rintro rfl
      simp
  · simp
  · intro a b h
    exact congrArg Prod.fst h
