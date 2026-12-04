import OMAStatements.S_mo_97949

-- Problem: mo-97949
-- Upstream: formal-conjectures statements/mo-97949.lean (declaration OMA.S_mo_97949.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. adj a b iff a 1 = b 0, so w = (u 1, v 0) is the only choice.
-/

theorem OMA.solution : type_of% @OMA.S_mo_97949.main := by
  intro A u v
  have key : ∀ a b : Fin 2 → A, OMA.S_mo_97949.adj a b ↔ a 1 = b 0 := by
    intro a b
    constructor
    · rintro ⟨t, -, h1, h2, -⟩
      rw [← h1, h2]
    · intro h
      exact ⟨![a 0, a 1, b 1], rfl, rfl, h, rfl⟩
  refine ⟨![u 1, v 0], ⟨(key _ _).mpr rfl, (key _ _).mpr rfl⟩, ?_⟩
  · rintro w ⟨h1, h2⟩
    rw [key] at h1 h2
    funext i
    fin_cases i
    · simpa using h1.symm
    · simpa using h2
