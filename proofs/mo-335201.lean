import OMAStatements.S_mo_335201

theorem OMA.solution : type_of% @OMA.S_mo_335201.main := by
  intro A B _ s d₀ d₁ ba bb h0 h1 hb hid a b
  have key : ∀ x y, ba (s x) y = 0 := by
    intro x y
    have h := hid x y
    rw [hb, hb, h0, h1] at h
    have h2 : ba (s x) y + ba (s x) y - ba (s x) y = ba (s x) y - ba (s x) y := by rw [← h]
    simpa using h2
  rw [← h0 a]
  exact key _ _
