import OMAStatements.S_mo_272626

open OMA.S_mo_272626

theorem OMA.solution : type_of% @OMA.S_mo_272626.main := by
  constructor
  · intro V _ H e
    rfl
  · refine ⟨∅, {∅}, ?_, ?_⟩
    · simp
    · ext a b
      simp [twoSection]
