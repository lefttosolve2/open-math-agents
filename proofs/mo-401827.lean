import OMAStatements.S_mo_401827

theorem OMA.solution : type_of% @OMA.S_mo_401827.main := by
  constructor
  · intro X _ S w
    rfl
  · intro p
    classical
    by_cases hp : p
    · have hu : ∀ b : Bool, b ∈ OMA.S_mo_401827.conditionalSet p := by
        intro b
        exact Or.inr hp
      constructor
      · constructor
        · intro _
          exact not_not_intro hp
        · intro _
          exact ⟨by intro a _; cases a <;> decide, fun _ h => h true (hu true)⟩
      · constructor
        · intro _
          exact hp
        · intro _
          exact ⟨by intro a _; cases a <;> decide, fun _ h => ⟨true, hu true, h⟩⟩
    · have hb : ∀ a ∈ OMA.S_mo_401827.conditionalSet p, a ≤ false := by
        intro a ha
        change a = false ∨ p at ha
        exact le_of_eq (ha.resolve_right hp)
      constructor
      · constructor
        · intro h
          exact (by decide : ¬ true ≤ false) (h.2 false hb) |>.elim
        · intro h
          exact (h hp).elim
      · constructor
        · intro h
          obtain ⟨a, ha, hn⟩ := h.2 false (by decide)
          exact (hn (hb a ha)).elim
        · intro h
          exact (hp h).elim
