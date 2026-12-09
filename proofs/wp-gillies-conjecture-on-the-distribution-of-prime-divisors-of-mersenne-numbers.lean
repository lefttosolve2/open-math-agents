import OMAStatements.S_wp_gillies_conjecture_on_the_distribution_of_prime_divisors_of_mersenne_numbers

open OMA.S_wp_gillies_conjecture_on_the_distribution_of_prime_divisors_of_mersenne_numbers


theorem OMA.solution : type_of% @OMA.S_wp_gillies_conjecture_on_the_distribution_of_prime_divisors_of_mersenne_numbers.main := by
  intro p q hp hp2 hq hdiv
  have hm_odd : Odd (mersenne p) := by
    simpa using (mersenne_odd (p := p)).2 hp.ne_zero
  have hq_ne_two : q ≠ 2 := hm_odd.ne_two_of_dvd_nat hdiv
  have hq_odd : Odd q := hq.odd_of_ne_two hq_ne_two
  have hq_fact : Fact q.Prime := ⟨hq⟩
  have hp_fact : Fact p.Prime := ⟨hp⟩
  have hpow : (2 : ZMod q) ^ p = 1 := by
    have hzero : ((mersenne p : ℕ) : ZMod q) = 0 :=
      (ZMod.natCast_eq_zero_iff (mersenne p) q).2 hdiv
    rw [mersenne] at hzero
    have hle : 1 ≤ 2 ^ p := Nat.one_le_pow p 2 (by norm_num)
    rw [Nat.cast_sub hle] at hzero
    rw [sub_eq_zero] at hzero
    simpa using hzero
  have h2_ne_one : (2 : ZMod q) ≠ 1 := by
    intro h
    have hsub : ((2 - 1 : ℕ) : ZMod q) = 0 := by
      rw [Nat.cast_sub (by norm_num : 1 ≤ 2)]
      simpa using (sub_eq_zero.mpr h)
    have h1 : (1 : ZMod q) = 0 := by
      simpa only [Nat.reduceSub, Nat.cast_one] using hsub
    exact hq.ne_one (ZMod.one_eq_zero_iff.mp h1)
  have horder : orderOf (2 : ZMod q) = p := by
    exact orderOf_eq_prime hpow h2_ne_one
  have h2_ne_zero : (2 : ZMod q) ≠ 0 := by
    intro h
    have hq_dvd_two : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).1 h
    have hq_eq_two : q = 2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 hq_dvd_two
    exact hq_ne_two hq_eq_two
  have hp_dvd : p ∣ q - 1 := by
    have h := ZMod.orderOf_dvd_card_sub_one (p := q) (a := (2 : ZMod q)) h2_ne_zero
    rwa [horder] at h
  have htwo_dvd : 2 ∣ q - 1 := by
    obtain ⟨k, hk⟩ := hq_odd
    use k
    omega
  have h2p_dvd : 2 * p ∣ q - 1 := by
    have h := Nat.Prime.dvd_mul_of_dvd_ne (p1 := p) (p2 := 2) (n := q - 1)
      hp2 hp Nat.prime_two hp_dvd htwo_dvd
    simpa [Nat.mul_comm] using h
  constructor
  · exact h2p_dvd
  · have hq_sub_pos : 0 < q - 1 := by
      have := hq.two_le
      omega
    have hle : 2 * p ≤ q - 1 := Nat.le_of_dvd hq_sub_pos h2p_dvd
    omega
