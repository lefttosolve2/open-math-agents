import OMAStatements.S_mo_164983

-- Classification of groups of cardinality four via exponent of p² groups.
theorem OMA.solution : type_of% @OMA.S_mo_164983.main := by
  intro G _ _ h
  have h4 : Nat.card G = 2 ^ 2 := by norm_num [h]
  by_cases hc : IsCyclic G
  · constructor
    · left; exact hc
    · intro hn
      have hk : Monoid.exponent G = 2 := hn.2.exponent_two
      have he := hc.exponent_eq_card
      omega
  · have hex : Monoid.exponent G = 2 :=
      (not_isCyclic_iff_exponent_eq_prime (by decide : Nat.Prime 2) h4).mp hc
    constructor
    · right; exact ⟨h, hex⟩
    · intro hn
      exact hc hn.1


