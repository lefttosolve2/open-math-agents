import OMAStatements.S_mo_164983

theorem OMA.solution : type_of% @OMA.S_mo_164983.main := by
  classical
  intro G _ _ hG
  have hchar : ¬ IsCyclic G ↔ Monoid.exponent G = 2 :=
    not_isCyclic_iff_exponent_eq_prime Nat.prime_two (by simpa using hG)
  constructor
  · by_cases hc : IsCyclic G
    · exact Or.inl hc
    · exact Or.inr ⟨hG, hchar.mp hc⟩
  · rintro ⟨hc, hk⟩
    exact hchar.mpr hk.exponent_two hc