import OMAReductions.R_HyperperfectNumber_minoli_bear_hyperperfect_conjecture_R1_H4_R1
import Mathlib

/-!
Proof of `HyperperfectNumber.minoli_bear_hyperperfect_conjecture.R1.H4.R1.H1`:
both classical constructions (`n = (k + d)(k + e)` with `d * e = k^2 + 1`, and Minoli-Bear
`n = p^2 * q` with `p = (3k + 1)/2`, `q = 3k + 4`) yield a `k`-hyperperfect number.
-/

namespace OMA.HyperperfectMinoliBear

open HyperperfectNumber ArithmeticFunction

private lemma sum_properDivisors_add_self {n : ℕ} (hn : 0 < n) :
    (∑ d ∈ n.properDivisors, d) + n = sigma 1 n := by
  rw [sigma_one_apply]
  have hmem : n ∈ n.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, hn.ne'⟩
  have h1 : n.properDivisors = n.divisors.erase n := by ext d; simp only [Nat.mem_properDivisors, Finset.mem_erase, Nat.mem_divisors]; exact ⟨fun ⟨hd, hlt⟩ => ⟨hlt.ne, hd, hn.ne'⟩, fun ⟨hne, hd, _⟩ => ⟨hd, lt_of_le_of_ne (Nat.le_of_dvd hn hd) hne⟩⟩
  rw [h1, Finset.sum_erase_add _ _ hmem]

private lemma sigma_one_prime {p : ℕ} (hp : p.Prime) : sigma 1 p = p + 1 := by
  rw [sigma_one_apply, hp.divisors, Finset.sum_pair hp.ne_one.symm]
  omega

private lemma sigma_one_prime_sq {p : ℕ} (hp : p.Prime) : sigma 1 (p ^ 2) = 1 + p + p ^ 2 := by
  rw [sigma_one_apply, Nat.divisors_prime_pow hp]
  simp [Finset.sum_range_succ]

end OMA.HyperperfectMinoliBear

theorem OMA.solution :
    OMA.R_HyperperfectNumber_minoli_bear_hyperperfect_conjecture_R1_H4_R1.H1 := by
  open OMA.HyperperfectMinoliBear ArithmeticFunction in
  intro k hk h
  rcases h with ⟨d, e, hde, hmul, hp, hq⟩ | ⟨hodd, hp, hq⟩
  · -- Case 1: n = (k + d) * (k + e)
    set p := k + d
    set q := k + e
    have hpq_ne : p ≠ q := by omega
    have hcop : p.Coprime q := (Nat.coprime_primes hp hq).mpr hpq_ne
    have hn_gt1 : 1 < p * q := by
      have := hp.two_le; have := hq.two_le; nlinarith
    refine ⟨p * q, by omega, hn_gt1, ?_⟩
    have hsig : sigma 1 (p * q) = (p + 1) * (q + 1) := by
      rw [isMultiplicative_sigma.map_mul_of_coprime hcop, sigma_one_prime hp, sigma_one_prime hq]
    have hsum := sum_properDivisors_add_self (show 0 < p * q by omega)
    rw [hsig] at hsum
    have hprop : ∑ x ∈ (p * q).properDivisors, x = p + q + 1 := by nlinarith
    rw [hprop, Nat.add_sub_cancel]
    have : p * q = 1 + k * (p + q) := by
      dsimp only [p, q]
      nlinarith
    exact this
  · -- Case 2: Minoli-Bear n = p ^ 2 * q with p = (3 * k + 1) / 2, q = 3 * k + 4
    set p := (3 * k + 1) / 2
    set q := 3 * k + 4
    have h2p : 2 * p = 3 * k + 1 := by
      obtain ⟨m, hm⟩ := hodd
      dsimp only [p]
      omega
    have hpq_ne : p ≠ q := by omega
    have hcop : (p ^ 2).Coprime q := ((Nat.coprime_primes hp hq).mpr hpq_ne).pow_left 2
    have hn_gt1 : 1 < p ^ 2 * q := by
      have := hp.two_le; have := hq.two_le; nlinarith
    refine ⟨p ^ 2 * q, by omega, hn_gt1, ?_⟩
    have hsig : sigma 1 (p ^ 2 * q) = (1 + p + p ^ 2) * (q + 1) := by
      rw [isMultiplicative_sigma.map_mul_of_coprime hcop, sigma_one_prime_sq hp, sigma_one_prime hq]
    have hsum := sum_properDivisors_add_self (show 0 < p ^ 2 * q by omega)
    rw [hsig] at hsum
    have hprop : ∑ x ∈ (p ^ 2 * q).properDivisors, x = (p + p ^ 2 + q + p * q) + 1 := by
      nlinarith
    rw [hprop, Nat.add_sub_cancel]
    have hq_eq : q = 3 * k + 4 := rfl
    nlinarith
