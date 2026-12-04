import OMAStatements.S_mo_201827

-- Problem: mo-201827
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_201827.main := by
  intro t x s ht
  constructor
  · rintro ⟨h1, h2⟩
    rcases abs_cases x with ⟨e1, f1⟩ | ⟨e1, f1⟩ <;> rcases abs_cases (x - t) with ⟨e2, f2⟩ | ⟨e2, f2⟩ <;>
      rcases abs_cases (x - t/2) with ⟨e3, f3⟩ | ⟨e3, f3⟩ <;> linarith
  · intro h
    constructor <;>
    rcases abs_cases x with ⟨e1, f1⟩ | ⟨e1, f1⟩ <;> rcases abs_cases (x - t) with ⟨e2, f2⟩ | ⟨e2, f2⟩ <;>
      rcases abs_cases (x - t/2) with ⟨e3, f3⟩ | ⟨e3, f3⟩ <;> linarith
