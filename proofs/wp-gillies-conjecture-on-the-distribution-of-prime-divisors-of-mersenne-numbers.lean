import OMAStatements.S_wp_gillies_conjecture_on_the_distribution_of_prime_divisors_of_mersenne_numbers
import Mathlib

theorem OMA.solution : type_of% @OMA.S_wp_gillies_conjecture_on_the_distribution_of_prime_divisors_of_mersenne_numbers.main := by
  intro p q hp hp2 hq hdiv
  have := Fact.mk hp
  have := Fact.mk hq
  have hdiv' : q ∣ 2 ^ p - 1 := by simpa [mersenne] using hdiv
  have hq2 : q ≠ 2 := by
    rintro rfl
    have h2 : 2 ∣ 2 ^ p := dvd_pow_self 2 hp.ne_zero
    have hpos : 1 ≤ 2 ^ p := Nat.one_le_two_pow
    omega
  have hmod : (2 : ZMod q) ^ p = 1 := by
    have hpos : 1 ≤ 2 ^ p := Nat.one_le_two_pow
    have : ((2 ^ p - 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hdiv'
    rw [Nat.cast_sub hpos] at this
    push_cast at this
    exact sub_eq_zero.1 this
  have hne : (2 : ZMod q) ≠ 0 := by
    intro h
    have : ((2:ℕ) : ZMod q) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 this
    exact hq2 this
  have hord : orderOf (2 : ZMod q) = p := by
    apply orderOf_eq_prime hmod
    intro h
    have h2 : (2:ZMod q) - 1 = 0 := sub_eq_zero.2 h
    norm_num at h2
  have hd : p ∣ q - 1 := hord ▸ ZMod.orderOf_dvd_card_sub_one hne
  have hodd : 2 ∣ q - 1 := by
    rcases hq.eq_two_or_odd' with h | h
    · exact absurd h hq2
    · obtain ⟨k, hk⟩ := h
      exact ⟨k, by omega⟩
  have hcop : Nat.Coprime 2 p := by
    rw [Nat.coprime_primes Nat.prime_two hp]
    exact fun h => hp2 h.symm
  have h2p : 2 * p ∣ q - 1 := hcop.mul_dvd_of_dvd_of_dvd hodd hd
  refine ⟨h2p, ?_⟩
  have hq3 := hq.two_le
  have := Nat.le_of_dvd (by omega) h2p
  omega
