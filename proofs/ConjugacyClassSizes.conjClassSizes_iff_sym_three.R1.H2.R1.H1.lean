import OMAReductions.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_R1_H2_R1

/-!
Proof of `OMA.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_R1_H2_R1.H1`.
-/

theorem OMA.solution : OMA.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_R1_H2_R1.H1 := by
  intro hmain G _ _ _ hdist hrat hcenter heven
  have hpos : 0 < Nat.card G := Nat.card_pos
  have hodd_prime : ∃ p : ℕ, p.Prime ∧ Odd p ∧ p ∣ Nat.card G := by
    obtain ⟨k, m, hm_odd, hm_eq⟩ := Nat.exists_eq_two_pow_mul_odd hpos.ne'
    by_cases hm1 : m = 1
    · exfalso
      have hcard : Nat.card G = 2 ^ k := by
        simpa [hm1] using hm_eq
      have hpg : IsPGroup 2 G := IsPGroup.of_card hcard
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      have hnt : Nontrivial (Subgroup.center G) := hpg.center_nontrivial
      obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, hab⟩ := hnt
      rw [hcenter, Subgroup.mem_bot] at ha hb
      exact hab (Subtype.ext (ha.trans hb.symm))
    · refine ⟨m.minFac, Nat.minFac_prime hm1, ?_, ?_⟩
      · exact hm_odd.of_dvd_nat (Nat.minFac_dvd m)
      · rw [hm_eq]
        exact dvd_mul_of_dvd_right (Nat.minFac_dvd m) _
  have h6 : 6 ≤ Nat.card G := by
    obtain ⟨p, hp, hp_odd, hp_dvd⟩ := hodd_prime
    have h2_dvd : 2 ∣ Nat.card G := even_iff_two_dvd.mp heven
    have hp_ne2 : p ≠ 2 := by
      intro h
      subst h
      exact (Nat.not_even_iff_odd.mpr hp_odd) even_two
    have hcop : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).mpr hp_ne2.symm
    have h2p_dvd : 2 * p ∣ Nat.card G := hcop.mul_dvd_of_dvd_of_dvd h2_dvd hp_dvd
    have h2p_le : 2 * p ≤ Nat.card G := Nat.le_of_dvd hpos h2p_dvd
    have hp2 : 2 ≤ p := hp.two_le
    omega
  have hnonab : ∃ g h : G, g * h ≠ h * g := by
    obtain ⟨g, hg⟩ := exists_ne (1 : G)
    have hg_not : g ∉ Subgroup.center G := by
      rw [hcenter, Subgroup.mem_bot]
      exact hg
    rw [Subgroup.mem_center_iff] at hg_not
    simp only [not_forall] at hg_not
    obtain ⟨h, hh⟩ := hg_not
    exact ⟨g, h, Ne.symm hh⟩
  have hinv : ∀ x : G, IsConj x x⁻¹ := by
    intro x
    have hcop : (Nat.card G).Coprime (Nat.card G - 1) := by
      rw [Nat.coprime_iff_gcd_eq_one]
      have hd1 : Nat.gcd (Nat.card G) (Nat.card G - 1) ∣ Nat.card G := Nat.gcd_dvd_left _ _
      have hd2 : Nat.gcd (Nat.card G) (Nat.card G - 1) ∣ Nat.card G - 1 := Nat.gcd_dvd_right _ _
      have hd : Nat.gcd (Nat.card G) (Nat.card G - 1) ∣ Nat.card G - (Nat.card G - 1) :=
        Nat.dvd_sub hd1 hd2
      have h1 : Nat.card G - (Nat.card G - 1) = 1 := by omega
      rw [h1] at hd
      exact Nat.dvd_one.mp hd
    have hconj : IsConj x (x ^ (Nat.card G - 1)) := hrat x (Nat.card G - 1) hcop
    have hpow : x ^ Nat.card G = 1 := by
      rw [Nat.card_eq_fintype_card]
      exact pow_card_eq_one
    have hmul : x ^ (Nat.card G - 1) * x = 1 := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega), hpow]
    have heq : x ^ (Nat.card G - 1) = x⁻¹ := eq_inv_of_mul_eq_one_left hmul
    rwa [heq] at hconj
  exact hmain G hdist hrat hcenter heven h6 hodd_prime hnonab hinv
