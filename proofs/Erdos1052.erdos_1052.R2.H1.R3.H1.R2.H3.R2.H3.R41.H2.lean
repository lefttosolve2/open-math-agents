-- Step Erdos1052.erdos_1052.R2.H1.R3.H1.R2.H3.R2.H3.R41.H2

import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R2_H3_R2_H3_R41
import Mathlib
open OMA.R_Erdos1052_erdos_1052_R2 (mem_udiv self_mem_udiv proper_eq_erase sum_udiv_eq_sum_proper_add sum_udiv_of_isUnitaryPerfect factorization_of_mem_udiv ppart_ne_zero factorization_ppart primeFactors_ppart ppart_mem_udiv eq_ppart_of_mem_udiv sum_udiv_eq_prod)

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R4.H2.R41.H2: the smallest odd prime factor p of a unitary
-- perfect number n, when n.factorization p = 1, has p + 1 a power of 2.
-- Proof: the balance equation prod over p^e || n of (1 + p^e) = 2n gives p + 1 | 2n. An odd prime r
-- dividing p + 1 then divides n, so p <= r by minimality; r <= p + 1, r = p would give p | 1, and
-- r = p + 1 is impossible since p + 1 is even and r is odd. So 2 is the only prime factor of p + 1.
-- The lemmas mem_udiv through prod_eq_two_mul (the balance equation) are copied from weed1231's merged
-- proofs/Erdos1052.erdos_1052.R3.H2.R1.H2.R2.H2.R3.H1.lean, which reproduces them from the merged
-- reduction Erdos1052.erdos_1052.R1 by adammcarter.

namespace OMA.Desk5UPMersenne

-- Membership in the set of all unitary divisors of n (n itself included).
-- A unitary perfect number is positive and its unitary divisor sum equals 2 * n.
-- Product formula: the unitary divisor sum of n is the product of (1 + p^a) over p^a || n.
-- Balance equation: for a unitary perfect n the product of (1 + p^e) over p^e || n is 2 * n.
theorem prod_eq_two_mul {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  obtain ⟨hpos, hs⟩ := sum_udiv_of_isUnitaryPerfect h
  rw [← sum_udiv_eq_prod hpos.ne']
  exact hs

-- p + 1 is a power of 2 when p is the smallest odd prime factor of n and p || n.
theorem two_pow_of_min {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hp : p ∈ n.primeFactors)
    (hp2 : p ≠ 2) (hmin : ∀ q ∈ n.primeFactors, q ≠ 2 → p ≤ q) (hfac : n.factorization p = 1) :
    ∃ c : ℕ, p + 1 = 2 ^ c := by
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hn0 : n ≠ 0 := hn.2.ne'
  have hdvd : p + 1 ∣ 2 * n := by
    have h := Finset.dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) hp
    rw [prod_eq_two_mul hn] at h
    simp only [hfac, pow_one] at h
    rwa [add_comm] at h
  have hodd : Odd p := hpp.odd_of_ne_two hp2
  have hp3 : 3 ≤ p := by
    have := hpp.two_le
    rcases hodd with ⟨k, hk⟩
    omega
  refine ⟨(p + 1).primeFactorsList.length, Nat.eq_prime_pow_of_unique_prime_dvd (by omega) ?_⟩
  intro r hr hrd
  by_contra hr2
  have hrodd : Odd r := hr.odd_of_ne_two hr2
  have hcop : Nat.Coprime r 2 := (Nat.coprime_primes hr Nat.prime_two).mpr hr2
  have hrn : r ∣ n := hcop.dvd_of_dvd_mul_left (dvd_trans hrd hdvd)
  have hrmem : r ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hr, hrn, hn0⟩
  have hpr : p ≤ r := hmin r hrmem hr2
  obtain ⟨k, hk⟩ := hrd
  rcases hrodd with ⟨a, ha⟩
  rcases hodd with ⟨b, hb⟩
  rcases k with _ | _ | k
  · simp at hk
  · simp at hk
    omega
  · nlinarith

end OMA.Desk5UPMersenne

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R2_H3_R2_H3_R41.H2 := by
  intro n p hn hp hp2 hmin hfac
  exact OMA.Desk5UPMersenne.two_pow_of_min hn hp hp2 hmin hfac
