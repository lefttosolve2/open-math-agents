import OMAStatements.S_mo_117296

theorem OMA.solution : type_of% @OMA.S_mo_117296.main := by
  intro p l hp hl
  have : Fact l.Prime := ⟨hl⟩
  constructor
  · rintro ⟨n, hn⟩
    have h0 : (∑ i ∈ Finset.range p, (n : ZMod l) ^ i) = 0 := by
      have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ l).2 hn
      push_cast at h
      exact h
    by_cases h1 : (n : ZMod l) = 1
    · left
      rw [h1] at h0
      simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at h0
      have hlp : l ∣ p := (ZMod.natCast_eq_zero_iff p l).1 h0
      exact (Nat.prime_dvd_prime_iff_eq hl hp).1 hlp
    · right
      have hpow : (n : ZMod l) ^ p = 1 := by
        have h := mul_geom_sum (n : ZMod l) p
        rw [h0, mul_zero] at h
        exact sub_eq_zero.1 h.symm
      have hne : (n : ZMod l) ≠ 0 := by
        intro h
        rw [h, zero_pow hp.ne_zero] at hpow
        exact zero_ne_one hpow
      have hord : orderOf (n : ZMod l) = p := by
        have hd := orderOf_dvd_of_pow_eq_one hpow
        rcases (Nat.dvd_prime hp).1 hd with h | h
        · exact absurd (orderOf_eq_one_iff.1 h) h1
        · exact h
      have hdvd : p ∣ l - 1 := by
        rw [← hord]
        exact ZMod.orderOf_dvd_card_sub_one hne
      exact ((Nat.modEq_iff_dvd' hl.one_le).2 hdvd).symm
  · rintro (h | h)
    · subst h
      exact ⟨1, by simp⟩
    · have hdvd : p ∣ l - 1 := (Nat.modEq_iff_dvd' hl.one_le).1 h.symm
      have : Fact p.Prime := ⟨hp⟩
      have hcard : Fintype.card (ZMod l)ˣ = l - 1 := ZMod.card_units l
      obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card p (by rw [hcard]; exact hdvd)
      have hup : u ^ p = 1 := by
        rw [← hu]
        exact pow_orderOf_eq_one u
      have hap : ((u : ZMod l)) ^ p = 1 := by
        rw [← Units.val_pow_eq_pow_val, hup, Units.val_one]
      have ha1 : (u : ZMod l) ≠ 1 := by
        intro h1
        have hu1 : u = 1 := Units.ext (by rw [h1, Units.val_one])
        rw [hu1, orderOf_one] at hu
        exact hp.one_lt.ne hu
      have hsum : (∑ i ∈ Finset.range p, (u : ZMod l) ^ i) = 0 := by
        have h := mul_geom_sum (u : ZMod l) p
        rw [hap, sub_self] at h
        rcases mul_eq_zero.1 h with h' | h'
        · exact absurd (sub_eq_zero.1 h') ha1
        · exact h'
      refine ⟨((u : ZMod l).val : ℤ), ?_⟩
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ l).1
      push_cast
      rw [ZMod.natCast_zmod_val]
      exact hsum
