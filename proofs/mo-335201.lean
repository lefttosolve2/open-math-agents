import OMAStatements.S_mo_335201

theorem OMA.solution : type_of% @OMA.S_mo_335201.main := by
  intro A B _ s d₀ d₁ ba bb hs₀ hs₁ hsb hid a b
  have h1 := hid (d₀ a) b
  rw [hs₀ a, hsb (d₀ a) (d₀ b), hsb (d₀ a) (d₁ b), hs₀ a, hs₀ b, hs₁ b] at h1
  exact left_eq_add.mp h1
