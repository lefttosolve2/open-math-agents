import OMAStatements.S_arxiv_2306_15300

-- Credit: @nijv (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_arxiv_2306_15300.main := by
  intro n hn
  obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul n (by omega)
  exact ⟨p, hp, hlt, hle⟩
