import OMAStatements.S_mo_187699

theorem OMA.solution : type_of% @OMA.S_mo_187699.main := by
  intro p hp
  constructor
  · intro d hd
    exact (Nat.dvd_prime hp).mp hd
  · intro a b
    constructor
    · intro h
      have hb : b ≤ 1 := by nlinarith [hp.two_le]
      interval_cases b <;> simp_all
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp