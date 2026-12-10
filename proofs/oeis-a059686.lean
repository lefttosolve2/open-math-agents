import OMAStatements.S_oeis_a059686
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a059686.main) := by
  intro h
  obtain ⟨f, hf, -⟩ := h 0 1 (by
    intro i hi1 hi2
    have : i = 1 := le_antisymm hi2 hi1
    subst this
    exact Nat.not_prime_one)
  obtain ⟨hp, hd⟩ := hf 1 le_rfl le_rfl
  have h1 : f 1 = 1 := Nat.dvd_one.mp (by simpa using hd)
  exact Nat.not_prime_one (h1 ▸ hp)
