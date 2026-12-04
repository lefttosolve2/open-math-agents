import OMAStatements.S_mo_272626

-- Credit: @Oceanswave

open OMA.S_mo_272626

theorem OMA.solution : type_of% @OMA.S_mo_272626.main := by
  constructor
  · intro V _ H e
    ext v
    rfl
  · refine ⟨{{0, 1, 2}}, {{0, 1}, {1, 2}, {0, 2}}, by decide, ?_⟩
    ext a b
    simp only [twoSection]
    fin_cases a <;> fin_cases b <;> decide
