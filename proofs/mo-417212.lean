import OMAStatements.S_mo_417212

theorem OMA.solution : type_of% @OMA.S_mo_417212.main := by
  intro n
  constructor
  · rintro ⟨a, b, rfl⟩; omega
  · intro hn
    by_cases he : n % 2 = 0
    · exact ⟨n / 2, 0, by omega⟩
    · exact ⟨(n - 3) / 2, 1, by omega⟩
