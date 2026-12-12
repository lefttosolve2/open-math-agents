import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2_H2_R1_H1_R41
import Mathlib
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (mem_udiv self_mem_udiv proper_eq_erase sum_udiv_eq_sum_proper_add sum_udiv_of_isUnitaryPerfect factorization_of_mem_udiv ppart_ne_zero factorization_ppart primeFactors_ppart ppart_mem_udiv eq_ppart_of_mem_udiv sum_udiv_eq_prod prod_primeFactors_pow_self prod_eq_two_mul)
-- Same statement as proofs/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H3.R3.H2.R1.H1.R41.H2.lean (proved by Hankyone); proof adapted to this step.

-- Step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H3.R3.H2.R1.H1.R41.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H3.R3.H2.R1.H1.R41
--
-- The smallest odd prime factor p of a unitary perfect number n, when it divides n exactly
-- once, is a Mersenne prime: p + 1 is a power of 2.  Proof: p + 1 is one of the factors of the
-- product formula prod (1 + q) = 2 n, so it divides 2 n.  If p + 1 were not a power of 2 it
-- would have an odd prime factor r; then r divides n, so r >= p by minimality, while
-- p + 1 = r k with k >= 2 (k = 1 would make r = p + 1 even), so 2 r <= p + 1: a contradiction.
--
-- The lemmas from mem_udiv to prod_eq_two_mul (the product formula) are copied from the merged

namespace OMA.E1052Bottom

-- Membership in the set of all unitary divisors of n (n itself included).

-- A unitary perfect number is positive and its unitary divisor sum equals 2 * n.

-- Product formula: the unitary divisor sum of n is the product of (1 + p^a) over p^a || n.

-- Balance equation: for a unitary perfect n the product of (1 + p^a) over p^a || n is 2 * n.
end OMA.E1052Bottom

open OMA.E1052Bottom in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2_H2_R1_H1_R41.H2 := by
  intro n p hn hp hp2 hmin he
  have hpos : 0 < n := hn.2
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hbal := prod_eq_two_mul hn
  have hdvd : p + 1 ∣ 2 * n := by
    rw [← hbal]
    have h := Finset.dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) hp
    simp only [he, pow_one] at h
    rw [add_comm]
    exact h
  rcases Nat.eq_two_pow_or_exists_odd_prime_and_dvd (p + 1) with ⟨c, hc⟩ | ⟨r, hr, hrd, hrodd⟩
  · exact ⟨c, hc⟩
  · exfalso
    have hr2 : r ≠ 2 := by
      rintro rfl
      exact (by decide : ¬ Odd 2) hrodd
    have hrn : r ∣ n := (hr.dvd_mul.mp (hrd.trans hdvd)).resolve_left
      (fun h => hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h))
    have hle : p ≤ r := hmin r (Nat.mem_primeFactors.mpr ⟨hr, hrn, hpos.ne'⟩) hr2
    obtain ⟨i, hi⟩ := hpp.odd_of_ne_two hp2
    obtain ⟨j, hj⟩ := hrodd
    obtain ⟨k, hk⟩ := hrd
    have hp3 := hpp.two_le
    rcases k with _ | _ | k
    · omega
    · omega
    · have h2r : r * 2 ≤ r * (k + 1 + 1) := Nat.mul_le_mul_left r (by omega)
      omega

