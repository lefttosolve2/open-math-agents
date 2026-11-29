import OMAStatements.S_wp_gillies_conjecture_on_the_distribution_of_prime_divisors_of_mersenne_numbers
import Mathlib

/-!
`2` has order `p` modulo `q`, so `p ∣ q - 1`; `q` is odd, so `2 ∣ q - 1`; and `p` is odd.
-/

theorem OMA.solution :
    type_of% @OMA.S_wp_gillies_conjecture_on_the_distribution_of_prime_divisors_of_mersenne_numbers.main := by
  intro p q hp hp2 hq hdvd
  haveI := Fact.mk hq
  haveI := Fact.mk hp
  obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, by have := hp.pos; omega⟩
  have h2p : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
  have hq2 : q ≠ 2 := by
    rintro rfl
    rw [mersenne, pow_succ] at hdvd
    omega
  have hpow : (2 : ZMod q) ^ (k + 1) = 1 := by
    have h := (ZMod.natCast_eq_zero_iff (mersenne (k + 1)) q).mpr hdvd
    rw [mersenne, Nat.cast_sub h2p] at h
    push_cast at h
    exact sub_eq_zero.mp h
  have h21 : (2 : ZMod q) ≠ 1 := by
    intro h
    have h10 : (1 : ZMod q) = 0 := by linear_combination h
    exact one_ne_zero h10
  have h20 : (2 : ZMod q) ≠ 0 := by
    intro h
    rw [h, zero_pow (Nat.succ_ne_zero k)] at hpow
    exact zero_ne_one hpow
  have hord : orderOf (2 : ZMod q) = k + 1 := orderOf_eq_prime hpow h21
  have hpd : k + 1 ∣ q - 1 := by
    rw [← hord]
    exact ZMod.orderOf_dvd_card_sub_one h20
  have hodd : 2 ∣ q - 1 := by
    rcases hq.eq_two_or_odd with h | h
    · exact absurd h hq2
    · omega
  have hcop : Nat.Coprime 2 (k + 1) := (Nat.coprime_primes Nat.prime_two hp).mpr (Ne.symm hp2)
  have h2pd : 2 * (k + 1) ∣ q - 1 := hcop.mul_dvd_of_dvd_of_dvd hodd hpd
  refine ⟨h2pd, ?_⟩
  have hq1 : 0 < q - 1 := by
    have := hq.two_le
    omega
  have := Nat.le_of_dvd hq1 h2pd
  omega
