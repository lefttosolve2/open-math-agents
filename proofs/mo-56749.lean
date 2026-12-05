import OMAStatements.S_mo_56749

theorem OMA.solution : type_of% @OMA.S_mo_56749.main := by
  intro m n t
  constructor
  · rintro ⟨a, b, ha, hb, rfl⟩
    exact Nat.add_le_add ha hb
  · intro h
    exact ⟨min t m, t - min t m, by omega, by omega, by omega⟩
