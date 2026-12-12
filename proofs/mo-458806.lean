import OMAStatements.S_mo_458806

theorem OMA.solution : type_of% @OMA.S_mo_458806.main := by
  intro z
  rw [← show z.natAbs = 1 ↔ z = 1 ∨ z = -1 by omega]
  simp only [Int.natCast_dvd]
  constructor
  · contrapose!
    exact Nat.exists_prime_and_dvd
  · intro h p hp
    simpa [h] using hp.ne_one
