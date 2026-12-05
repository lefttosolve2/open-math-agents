import OMAStatements.S_mo_97949

-- Problem: mo-97949
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_97949.main := by
  intro A u v
  have key : ∀ a b : Fin 2 → A, OMA.S_mo_97949.adj a b ↔ a 1 = b 0 := by
    intro a b
    constructor
    · rintro ⟨t, h0, h1, h2, h3⟩; rw [← h1, h2]
    · intro h; exact ⟨![a 0, a 1, b 1], rfl, rfl, h, rfl⟩
  refine ⟨![u 1, v 0], ⟨(key _ _).2 rfl, (key _ _).2 rfl⟩, fun w hw => ?_⟩
  have h1 := (key _ _).1 hw.1
  have h2 := (key _ _).1 hw.2
  funext i; fin_cases i
  · exact h1.symm
  · exact h2
