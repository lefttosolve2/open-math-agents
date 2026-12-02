import OMAStatements.S_mo_272626

theorem OMA.solution : type_of% @OMA.S_mo_272626.main := by
  refine ⟨?_, ?_⟩
  · intro V _ H e
    ext v
    rfl
  · let H : Finset (Finset (Fin 3)) := {{0, 1, 2}}
    let K : Finset (Finset (Fin 3)) := {{0, 1}, {1, 2}, {0, 2}}
    refine ⟨H, K, by decide, ?_⟩
    ext a b
    simp only [OMA.S_mo_272626.twoSection, H, K]
    fin_cases a <;> fin_cases b <;> decide
