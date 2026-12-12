import OMAStatements.S_mo_417212

theorem OMA.solution : type_of% @OMA.S_mo_417212.main := by
  intro n
  constructor
  · rintro ⟨a, b, h⟩
    omega
  · intro h
    by_cases he : n % 2 = 0
    · refine ⟨n / 2, 0, ?_⟩
      omega
    · refine ⟨(n - 3) / 2, 1, ?_⟩
      omega