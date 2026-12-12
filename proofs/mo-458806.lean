import OMAStatements.S_mo_458806

theorem OMA.solution : type_of% @OMA.S_mo_458806.main := by
  intro z
  constructor
  · intro h
    have hz : z.natAbs = 1 := by
      by_contra hn
      obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd hn
      exact h p hp (Int.natCast_dvd.mpr hd)
    omega
  · rintro (rfl | rfl) p hp <;> simp [Int.natCast_dvd, hp.ne_one]