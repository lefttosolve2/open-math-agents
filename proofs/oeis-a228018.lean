import OMAStatements.S_oeis_a228018
import Mathlib

/-!
Proof of the two claims of A228018.

* For a Mersenne prime p = 2^m - 1 the proper divisors of p^2 are 1 and p, with sum 2^m,
  a prime power with exponent m >= 2.
* If an even n is a term then n = 2^k with k >= 2, and the sum of its proper divisors is
  2^k - 1. This is not 1, so it would be r^j with r prime and j >= 2. For even j,
  r^j is an odd square, 1 mod 4, while 2^k - 1 is 3 mod 4. For odd j,
  r^j + 1 = (r + 1) * S with S = sum of r^i (-1)^(j-1-i), an odd number dividing 2^k,
  so S = 1 and r^j = r, contradicting j >= 2.
-/

namespace A228018Proof

open Finset

/-- r^j + 1 is never a power of two 2^k with k >= 2 when r is prime and j >= 2. -/
lemma no_pow (r j k : ℕ) (hr : r.Prime) (hj : 2 ≤ j) (hk : 2 ≤ k) (h : r ^ j + 1 = 2 ^ k) :
    False := by
  have e2 : 2 ^ k = 4 * 2 ^ (k - 2) := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]; congr 1; omega
  have hro : Odd r := by
    rcases hr.eq_two_or_odd' with h2 | h2
    · subst h2
      have : 2 ^ j = 4 * 2 ^ (j - 2) := by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]; congr 1; omega
      omega
    · exact h2
  rcases Nat.even_or_odd j with ⟨i, rfl⟩ | hjo
  · -- even exponent
    obtain ⟨t, ht⟩ : Odd (r ^ i) := hro.pow
    have e1 : r ^ (i + i) = (2 * t + 1) ^ 2 := by rw [← ht, ← pow_mul]; ring_nf
    rw [e1, e2] at h
    have : (2 * t + 1) ^ 2 = 4 * (t * t + t) + 1 := by ring
    omega
  · -- odd exponent
    set S : ℤ := ∑ i ∈ range j, (r : ℤ) ^ i * (-1) ^ (j - 1 - i) with hS
    have hgeom : S * ((r : ℤ) - (-1)) = (r : ℤ) ^ j - (-1) ^ j := geom_sum₂_mul _ _ _
    rw [hjo.neg_one_pow] at hgeom
    have hz : S * ((r : ℤ) + 1) = (2 : ℤ) ^ k := by
      have : ((r ^ j + 1 : ℕ) : ℤ) = ((2 ^ k : ℕ) : ℤ) := by rw [h]
      push_cast at this
      linarith
    have hSodd : Odd S := by
      have hcast : ((S : ℤ) : ZMod 2) = 1 := by
        rw [hS]
        push_cast
        have hr1 : ((r : ℕ) : ZMod 2) = 1 := (ZMod.natCast_eq_one_iff_odd).mpr hro
        have hm1 : (-1 : ZMod 2) = 1 := by decide
        rw [hr1, hm1]
        simp only [one_pow, mul_one, sum_const, card_range, nsmul_eq_mul]
        exact (ZMod.natCast_eq_one_iff_odd).mpr hjo
      exact (ZMod.intCast_eq_one_iff_odd).mp hcast
    have hdvd : S.natAbs ∣ 2 ^ k := by
      have : S ∣ (2 : ℤ) ^ k := ⟨(r : ℤ) + 1, hz.symm⟩
      have := Int.natAbs_dvd_natAbs.mpr this
      simpa [Int.natAbs_pow] using this
    obtain ⟨b, -, hb⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
    have hb0 : b = 0 := by
      have ho : Odd S.natAbs := Int.natAbs_odd.mpr hSodd
      rw [hb] at ho
      rcases Nat.eq_zero_or_pos b with h0 | h0
      · exact h0
      · exact absurd ho (by
          rw [Nat.not_odd_iff_even]; exact (Nat.even_pow.mpr ⟨even_two, by omega⟩))
    rw [hb0, pow_zero] at hb
    rcases Int.natAbs_eq S with h1 | h1 <;> rw [hb] at h1 <;> push_cast at h1
    · rw [h1, one_mul] at hz
      have hz' : r + 1 = 2 ^ k := by exact_mod_cast hz
      have : r ^ j = r ^ 1 := by rw [pow_one]; omega
      have := Nat.pow_right_injective hr.two_le this
      omega
    · rw [h1] at hz
      have : (0 : ℤ) < 2 ^ k := by positivity
      have : (0 : ℤ) ≤ r := by positivity
      linarith

lemma not_prime_pow {x n : ℕ} (hn : 2 ≤ n) : ¬ (x ^ n).Prime := by
  intro h; have := Nat.Prime.eq_one_of_pow h; omega

end A228018Proof

open A228018Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a228018.main := by
  refine ⟨?_, ?_⟩
  · rintro p hp ⟨m, rfl⟩
    have hm1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    have hm2 : 2 ≤ m := by
      by_contra hc
      interval_cases m <;> norm_num at hp
    refine ⟨Or.inr ⟨hp.isPrimePow.pow two_ne_zero, not_prime_pow le_rfl⟩, Or.inr ?_⟩
    rw [Nat.sum_properDivisors_prime_nsmul hp, geom_sum_two, Nat.sub_add_cancel hm1]
    exact ⟨Nat.prime_two.isPrimePow.pow (by omega), not_prime_pow hm2⟩
  · rintro n ⟨hn, hs⟩
    rcases Nat.even_or_odd n with he | ho
    swap
    · exact ho
    exfalso
    rcases hn with rfl | ⟨hpp, hnp⟩
    · exact absurd he (by decide)
    obtain ⟨q, k, hq, hk, rfl⟩ := (isPrimePow_nat_iff _).mp hpp
    have hq2 : q = 2 := by
      have : 2 ∣ q ^ k := even_iff_two_dvd.mp he
      exact ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp
        (Nat.prime_two.dvd_of_dvd_pow this)).symm
    subst hq2
    have hk2 : 2 ≤ k := by
      by_contra hc
      have : k = 1 := by omega
      subst this; exact hnp (by norm_num)
    rw [Nat.sum_properDivisors_prime_nsmul Nat.prime_two] at hs
    have hsum : ∑ x ∈ Finset.range k, 2 ^ x + 1 = 2 ^ k := by
      have := Nat.geomSum_eq (le_refl 2) k
      simp at this
      rw [this]; exact Nat.sub_add_cancel Nat.one_le_two_pow
    rcases hs with h1 | ⟨hpp', hnp'⟩
    · rw [h1] at hsum
      have : 2 ^ k = 4 * 2 ^ (k - 2) := by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]; congr 1; omega
      omega
    · obtain ⟨r, j, hr, hj, hrj⟩ := (isPrimePow_nat_iff _).mp hpp'
      have hj2 : 2 ≤ j := by
        by_contra hc
        have : j = 1 := by omega
        subst this; rw [← hrj] at hnp'; exact hnp' (by simpa using hr)
      rw [← hrj] at hsum
      exact no_pow r j k hr hj2 hk2 hsum
