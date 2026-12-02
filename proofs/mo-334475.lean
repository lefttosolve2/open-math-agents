import OMAStatements.S_mo_334475

theorem OMA.solution : type_of% @OMA.S_mo_334475.main := by
  intro n
  constructor
  · rintro ⟨d, h1, h2, hd⟩
    refine ⟨d, ?_, ?_⟩ <;> rwa [Nat.gcd_eq_left hd]
  · rintro ⟨x, h1, h2⟩
    exact ⟨Nat.gcd x n, h1, h2, Nat.gcd_dvd_right x n⟩
