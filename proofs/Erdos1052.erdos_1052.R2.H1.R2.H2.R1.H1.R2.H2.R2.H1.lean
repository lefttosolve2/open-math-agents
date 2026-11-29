import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R2_H2_R2

-- Step Erdos1052.erdos_1052.R2.H1.R2.H2.R1.H1.R2.H2.R2.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H1.R2.H2.R1.H1.R2.H2.R2
-- Credit: @Doraneko80
-- If an odd prime p divides 1 + q^r, then 2^(v2(r)+1) divides p-1.
-- q^r = -1 mod p, so with d = ord_p(q) we have d | 2r and d does not divide r, which
-- forces v2(d) = v2(r)+1; and d | p-1 by Fermat.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R2_H2_R2.H1 := by
  intro p q r hp hp2 hd

  haveI : Fact p.Prime := ⟨hp⟩
  have hne : (-1 : ZMod p) ≠ 1 := by
    intro h
    have h2 : (2 : ZMod p) = 0 := by
      have h3 : (-1 : ZMod p) + 1 = 1 + 1 := by rw [h]
      have h4 : (-1 : ZMod p) + 1 = 0 := by ring
      rw [h4] at h3
      rw [show (2 : ZMod p) = 1 + 1 by ring]
      exact h3.symm
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2
    rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h1
    · exact hp.ne_one h1
    · exact hp2 h1
  have hr0 : r ≠ 0 := by
    intro h
    rw [h, pow_zero] at hd
    have h2 : p ∣ 2 := by simpa using hd
    rcases (Nat.dvd_prime Nat.prime_two).mp h2 with h1 | h1
    · exact hp.ne_one h1
    · exact hp2 h1
  have hx0 : (q : ZMod p) ≠ 0 := by
    intro h
    have hpq : p ∣ q := (ZMod.natCast_eq_zero_iff q p).mp h
    have hqr : p ∣ q ^ r := dvd_pow hpq hr0
    have h1 : p ∣ 1 := by
      have h := Nat.dvd_sub hd hqr
      rwa [Nat.add_sub_cancel] at h
    exact hp.ne_one (Nat.dvd_one.mp h1)
  have h0 : (1 : ZMod p) + (q : ZMod p) ^ r = 0 := by
    have h := (ZMod.natCast_eq_zero_iff (1 + q ^ r) p).mpr hd
    rwa [Nat.cast_add, Nat.cast_pow, Nat.cast_one] at h
  have hxr : (q : ZMod p) ^ r = -1 := by
    rw [add_comm] at h0
    exact eq_neg_of_add_eq_zero_left h0
  have h2r : (q : ZMod p) ^ (2 * r) = 1 := by
    rw [mul_comm, pow_mul, hxr]; ring
  have hxr1 : (q : ZMod p) ^ r ≠ 1 := by
    rw [hxr]; exact hne
  set n : ℕ := orderOf (q : ZMod p) with hn
  have hdvd2r : n ∣ 2 * r := orderOf_dvd_iff_pow_eq_one.mpr h2r
  have hndvdr : ¬ n ∣ r := fun h => hxr1 (orderOf_dvd_iff_pow_eq_one.mp h)
  have hdvd_p1 : n ∣ p - 1 :=
    orderOf_dvd_iff_pow_eq_one.mpr (ZMod.pow_card_sub_one_eq_one hx0)
  have hn0 : n ≠ 0 := by
    intro h
    rw [h, Nat.zero_dvd] at hdvd2r
    omega
  have h2r0 : 2 * r ≠ 0 := by omega
  have hupper : padicValNat 2 n ≤ padicValNat 2 r + 1 := by
    have hdvd : 2 ^ padicValNat 2 n ∣ 2 * r :=
      dvd_trans ((padicValNat_dvd_iff_le hn0).mpr le_rfl) hdvd2r
    have h := (padicValNat_dvd_iff_le h2r0).mp hdvd
    rw [padicValNat.mul (by norm_num) hr0, padicValNat_self] at h
    omega
  have hlower : padicValNat 2 r < padicValNat 2 n := by
    by_contra hcon
    have hcon : padicValNat 2 n ≤ padicValNat 2 r := not_lt.mp hcon
    have hnr : n ∣ r := by
      rw [Nat.dvd_iff_prime_pow_dvd_dvd r n]
      intro s k hs hsk
      have h1 : s ^ k ∣ 2 * r := dvd_trans hsk hdvd2r
      by_cases hs2 : s = 2
      · subst hs2
        have hk : k ≤ padicValNat 2 n := (padicValNat_dvd_iff_le hn0).mp hsk
        exact (padicValNat_dvd_iff_le hr0).mpr (by omega)
      · have hsodd : Odd s := hs.odd_of_ne_two hs2
        have hcop : Nat.Coprime (s ^ k) 2 := by
          rw [Nat.coprime_two_right]
          exact hsodd.pow
        rw [mul_comm] at h1
        exact hcop.dvd_of_dvd_mul_right h1
    exact hndvdr hnr
  have hval : padicValNat 2 n = padicValNat 2 r + 1 := by omega
  have hdvdn : 2 ^ (padicValNat 2 r + 1) ∣ n := by
    rw [← hval]
    exact (padicValNat_dvd_iff_le hn0).mpr le_rfl
  exact dvd_trans hdvdn hdvd_p1
