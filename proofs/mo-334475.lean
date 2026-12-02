import OMAStatements.S_mo_334475

theorem OMA.solution : type_of% @OMA.S_mo_334475.main := by
  intro n
  constructor
  · rintro ⟨d, h₁, h₂, hd⟩
    exact ⟨d, by simpa [Nat.gcd_eq_left_iff_dvd.mpr hd] using h₁,
      by simpa [Nat.gcd_eq_left_iff_dvd.mpr hd] using h₂⟩
  · rintro ⟨x, h₁, h₂⟩
    exact ⟨Nat.gcd x n, h₁, h₂, Nat.gcd_dvd_right x n⟩
