import OMAReductions.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_R1_H2_R1

theorem OMA.solution : OMA.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_R1_H2_R1.H1 := by
  intro h2 G _ _ _ hD hr hz he
  have hpos : 0 < Nat.card G := Nat.card_pos
  have hodd : ∃ p : ℕ, p.Prime ∧ Odd p ∧ p ∣ Nat.card G := by
    by_contra hcon
    push_neg at hcon
    have huniq : ∀ {d : ℕ}, Nat.Prime d → d ∣ Nat.card G → d = 2 := by
      intro d hd hdvd
      by_contra hne
      exact hcon d hd (hd.odd_of_ne_two hne) hdvd
    have hcard := Nat.eq_prime_pow_of_unique_prime_dvd hpos.ne' huniq
    have hP : IsPGroup 2 G := IsPGroup.of_card hcard
    haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hnt := hP.center_nontrivial
    exact ((Subgroup.nontrivial_iff_ne_bot _).1 hnt) hz
  obtain ⟨p, hp, hpodd, hpdvd⟩ := hodd
  have h6 : 6 ≤ Nat.card G := by
    have h2dvd : 2 ∣ Nat.card G := even_iff_two_dvd.1 he
    have hp3 : 3 ≤ p := by
      have h2le := hp.two_le
      obtain ⟨k, hk⟩ := hpodd
      omega
    have hp2 : p ≠ 2 := by omega
    have hcop : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).2 (Ne.symm hp2)
    have hmul : 2 * p ∣ Nat.card G := Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h2dvd hpdvd
    have hle : 2 * p ≤ Nat.card G := Nat.le_of_dvd hpos hmul
    omega
  have hnc : ∃ g h : G, g * h ≠ h * g := by
    obtain ⟨g, hg⟩ := exists_ne (1 : G)
    have hgc : g ∉ Subgroup.center G := by
      rw [hz]
      exact fun h => hg (Subgroup.mem_bot.1 h)
    rw [Subgroup.mem_center_iff] at hgc
    push_neg at hgc
    obtain ⟨h, hh⟩ := hgc
    exact ⟨h, g, hh⟩
  have hinv : ∀ x : G, IsConj x x⁻¹ := by
    intro x
    have hcop : (Nat.card G).Coprime (Nat.card G - 1) :=
      (Nat.coprime_self_sub_right (by omega)).2 (Nat.coprime_one_right _)
    have hx := hr x (Nat.card G - 1) hcop
    rwa [pow_sub x (by omega : 1 ≤ Nat.card G), pow_card_eq_one', pow_one, one_mul] at hx
  exact h2 G hD hr hz he h6 ⟨p, hp, hpodd, hpdvd⟩ hnc hinv
