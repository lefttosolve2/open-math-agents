import OMAReductions.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_R1_H2_R1

-- Step ConjugacyClassSizes.conjClassSizes_iff_sym_three.R1.H2.R1.H1: hypothesis H1 of reduction ConjugacyClassSizes.conjClassSizes_iff_sym_three.R1.H2.R1
-- Credit: @ryanchard
-- Bridge: the extra hypotheses follow from the original ones. An odd prime divides |G|
-- (else G is a nontrivial 2-group with nontrivial center); hence 6 <= |G|; trivial center
-- gives non-commuting elements; rationality with n = |G| - 1 gives x conjugate to its inverse.

theorem OMA.solution : OMA.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_R1_H2_R1.H1 := by
  intro h G _ _ _ hd hrat hz hev
  have hpos : 0 < Nat.card G := Nat.card_pos
  -- an odd prime divides the order, else `G` is a nontrivial 2-group with trivial center
  have hodd : ∃ p : ℕ, p.Prime ∧ Odd p ∧ p ∣ Nat.card G := by
    by_contra hc
    push Not at hc
    have h2 := Nat.eq_prime_pow_of_unique_prime_dvd hpos.ne' (p := 2) (fun {d} hd hdv => by
      rcases hd.eq_two_or_odd' with h' | h'
      · exact h'
      · exact absurd hdv (hc d hd h'))
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hp : IsPGroup 2 G := IsPGroup.of_card h2
    have hnt := hp.center_nontrivial
    rw [hz] at hnt
    obtain ⟨a, b, hab⟩ := hnt
    apply hab
    rw [Subsingleton.elim a b]
  have h6 : 6 ≤ Nat.card G := by
    obtain ⟨p, hp, hpo, hpd⟩ := hodd
    have h2d : 2 ∣ Nat.card G := even_iff_two_dvd.mp hev
    have hcop : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).mpr (by
      rintro rfl; exact absurd hpo (by decide))
    have h2p : 2 * p ∣ Nat.card G := hcop.mul_dvd_of_dvd_of_dvd h2d hpd
    have hp3 : 3 ≤ p := by
      rcases hp.eq_two_or_odd' with h' | h'
      · subst h'; exact absurd hpo (by decide)
      · obtain ⟨j, hj⟩ := h'
        have := hp.two_le
        omega
    have := Nat.le_of_dvd hpos h2p
    omega
  have hnc : ∃ g h : G, g * h ≠ h * g := by
    by_contra hc
    push Not at hc
    obtain ⟨x, hx⟩ := exists_ne (1 : G)
    have hxz : x ∈ Subgroup.center G := Subgroup.mem_center_iff.mpr (fun g => hc g x)
    rw [hz, Subgroup.mem_bot] at hxz
    exact hx hxz
  have hinv : ∀ x : G, IsConj x x⁻¹ := by
    intro x
    have hc : (Nat.card G).Coprime (Nat.card G - 1) := by
      obtain ⟨m, hm⟩ : ∃ m, Nat.card G = m + 1 := ⟨Nat.card G - 1, by omega⟩
      rw [hm, Nat.add_sub_cancel]
      exact Nat.coprime_self_add_left.mpr (Nat.coprime_one_left m)
    have hx : x ^ (Nat.card G - 1) = x⁻¹ := by
      rw [eq_inv_iff_mul_eq_one, ← pow_succ, Nat.sub_add_cancel hpos, pow_card_eq_one']
    rw [← hx]
    exact hrat x _ hc
  exact h G hd hrat hz hev h6 hodd hnc hinv
