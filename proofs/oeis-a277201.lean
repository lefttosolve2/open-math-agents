import OMAStatements.S_oeis_a277201

lemma card_div_pp {p : ℕ} (hp : p.Prime) (e : ℕ) : (p ^ e).divisors.card = e + 1 := by
  simp [Nat.divisors_prime_pow hp]

lemma card_prime {n q : ℕ} (hq : q.Prime) (h : n.divisors.card = q) :
    ∃ p, p.Prime ∧ n = p ^ (q - 1) := by
  have hn0 : n ≠ 0 := by rintro rfl; subst h; norm_num at hq
  have hp : n.minFac.Prime := Nat.minFac_prime (by rintro rfl; subst h; norm_num at hq)
  set p := n.minFac
  have hsplit := Nat.ordProj_mul_ordCompl_eq_self n p
  have hcard := ((Nat.coprime_ordCompl hp hn0).pow_left (n.factorization p)).card_divisors_mul
  rw [hsplit, h, card_div_pp hp] at hcard
  have he : 1 ≤ n.factorization p :=
    (hp.dvd_iff_one_le_factorization hn0).1 (Nat.minFac_dvd n)
  rcases hq.eq_one_or_self_of_dvd _ (Dvd.intro _ hcard.symm) with h1 | h5
  · omega
  · rw [h5] at hcard
    rw [(Nat.divisors_card_eq_one_iff _).1
      (Nat.eq_of_mul_eq_mul_left hq.pos (hcard.symm.trans (mul_one q).symm))] at hsplit
    exact ⟨p, hp, by rw [← hsplit, mul_one, ← h5, Nat.add_sub_cancel]⟩

lemma odd_pow4 {p : ℕ} (hp : Odd p) : (p ^ 4 + 1) / 2 % 2 = 1 := by
  obtain ⟨t, rfl⟩ := hp
  have : (2 * t + 1) ^ 4 + 1 = 2 * (8 * t ^ 4 + 16 * t ^ 3 + 12 * t ^ 2 + 4 * t + 1) := by ring
  rw [this]
  omega

theorem OMA.solution : type_of% @OMA.S_oeis_a277201.main := by
  ext k
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h4, h5⟩
    obtain ⟨p, hp, hpk : 2 * k - 1 = p ^ 4⟩ := card_prime Nat.prime_five h5
    have hk1 : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with rfl | h
      · simp at h5
      · exact h
    have hpo : Odd p := hp.eq_two_or_odd'.resolve_left (by rintro rfl; norm_num at hpk; omega)
    have hkeq : k = (p ^ 4 + 1) / 2 := by omega
    have hko : k % 2 = 1 := by rw [hkeq]; exact odd_pow4 hpo
    rw [(Nat.coprime_two_left.2 (Nat.odd_iff.2 hko)).card_divisors_mul, Nat.prime_two.divisors] at h4
    simp at h4
    obtain ⟨q, hq, e⟩ := card_prime Nat.prime_two (n := k) (by omega)
    exact ⟨by rw [e]; simpa, p, hp, hkeq⟩
  · rintro ⟨hq, p, hp, rfl⟩
    have hpo : Odd p := hp.eq_two_or_odd'.resolve_left (by rintro rfl; norm_num at hq)
    have hev : (p ^ 4 + 1) % 2 = 0 := by
      have := Nat.odd_iff.1 (hpo.pow (n := 4)); omega
    refine ⟨?_, ?_⟩
    · rw [(Nat.coprime_two_left.2 (Nat.odd_iff.2 (odd_pow4 hpo))).card_divisors_mul,
        Nat.prime_two.divisors, hq.divisors,
        Finset.card_pair (by norm_num), Finset.card_pair hq.one_lt.ne]
    · have : 2 * ((p ^ 4 + 1) / 2) - 1 = p ^ 4 := by omega
      rw [this, card_div_pp hp]
