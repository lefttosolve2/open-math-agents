import OMAStatements.S_mo_44466

theorem OMA.solution : type_of% @OMA.S_mo_44466.main := by
  obtain ⟨p, hp, h1, h2⟩ := Nat.exists_prime_lt_and_le_two_mul (10 ^ 10 ^ 100) (by positivity)
  exact ⟨p, hp, h1, h2⟩
