import OMAStatements.S_wp_gillies_conjecture_on_the_distribution_of_prime_divisors_of_mersenne_numbers
import Mathlib

-- In ZMod q, 2^p = 1 and 2 ≠ 1, so 2 has order exactly p; that order divides q - 1 (Fermat).
-- q is odd, so 2 ∣ q - 1 too, and p odd gives 2p ∣ q - 1, hence 2p + 1 ≤ q.

theorem OMA.solution : type_of%
    @OMA.S_wp_gillies_conjecture_on_the_distribution_of_prime_divisors_of_mersenne_numbers.main := by
  intro p q hp hp2 hq hdvd
  have := Fact.mk hp
  have := Fact.mk hq
  have hpow : 1 ≤ 2 ^ p := Nat.one_le_two_pow
  have hq2 : q ≠ 2 := by
    rintro rfl
    have h1 : 2 ∣ 2 ^ p := dvd_pow_self 2 hp.ne_zero
    have h2 : 2 ∣ 2 ^ p - (2 ^ p - 1) := Nat.dvd_sub h1 hdvd
    rw [show 2 ^ p - (2 ^ p - 1) = 1 by omega] at h2
    omega
  have h2 : (2 : ZMod q) ^ p = 1 := by
    have h := (ZMod.natCast_eq_zero_iff (mersenne p) q).2 hdvd
    unfold mersenne at h
    rw [Nat.cast_sub hpow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, sub_eq_zero] at h
    exact h
  have hne : (2 : ZMod q) ≠ 1 := by
    intro h
    have h10 : (1 : ZMod q) = 0 := by linear_combination h
    exact one_ne_zero h10
  have h0 : (2 : ZMod q) ≠ 0 := by
    intro h
    rw [h, zero_pow hp.ne_zero] at h2
    exact zero_ne_one h2
  have hord : orderOf (2 : ZMod q) = p := orderOf_eq_prime h2 hne
  have hpd : p ∣ q - 1 := hord ▸ ZMod.orderOf_dvd_card_sub_one h0
  have hev : 2 ∣ q - 1 := by
    obtain ⟨r, hr⟩ := hq.odd_of_ne_two hq2
    exact ⟨r, by omega⟩
  have hcop : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).2 (Ne.symm hp2)
  have h2p : 2 * p ∣ q - 1 := Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop hev hpd
  refine ⟨h2p, ?_⟩
  have hq2le := hq.two_le
  have hpos : 0 < q - 1 := by omega
  have hle := Nat.le_of_dvd hpos h2p
  omega
