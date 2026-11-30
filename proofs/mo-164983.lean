import OMAStatements.S_mo_164983

theorem OMA.solution : type_of% @OMA.S_mo_164983.main := by
  intro G _ _ h
  constructor
  · by_cases hc : IsCyclic G
    · exact Or.inl hc
    · right
      have hp (g : G) : g^2 = 1 := by
        have hd : orderOf g ∣ 4 := h ▸ orderOf_dvd_natCard g
        have hn : orderOf g ≠ 4 := fun e =>
          hc (isCyclic_iff_exists_orderOf_eq_natCard.mpr ⟨g,e.trans h.symm⟩)
        have hd' : orderOf g ∣ 2^2 := hd
        obtain ⟨k,hk,he⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd'
        have hk' : k ≤ 1 := by
          by_contra! hbad
          have ek : k = 2 := by omega
          exact hn (by simpa [ek] using he)
        apply orderOf_dvd_iff_pow_eq_one.mp
        rw [he]
        simpa using pow_dvd_pow 2 hk'
      have hdiv := Monoid.exponent_dvd_of_forall_pow_eq_one hp
      refine ⟨h,?_⟩
      rcases (Nat.dvd_prime Nat.prime_two).1 hdiv with he | he
      · exfalso
        have hen : ∀ g : G, g = 1 := by
          intro g
          simpa [he] using Monoid.pow_exponent_eq_one g
        have hm : Nat.card G = 1 := Nat.card_eq_one_iff_exists.mpr ⟨1,hen⟩
        omega
      · exact he
  · rintro ⟨hc,hk⟩
    obtain ⟨g,hg⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp hc
    have he : orderOf g ∣ 2 := by
      simpa [hk.exponent_two] using Monoid.order_dvd_exponent g
    rw [hg,h] at he
    contradiction