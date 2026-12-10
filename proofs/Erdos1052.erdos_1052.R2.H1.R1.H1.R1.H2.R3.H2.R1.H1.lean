import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R3_H2_R1
open OMA.R_Erdos1052_erdos_1052_R2 (mem_udiv self_mem_udiv proper_eq_erase sum_udiv_eq_sum_proper_add sum_udiv_of_isUnitaryPerfect factorization_of_mem_udiv ppart_ne_zero factorization_ppart primeFactors_ppart ppart_mem_udiv eq_ppart_of_mem_udiv sum_udiv_eq_prod)

-- Step Erdos1052.erdos_1052.R2.H1.R1.H1.R1.H2.R3.H2.R1.H1: the factor 1 + 2 ^ a of the product formula divides 2 n, so odd prime valuations of 2 ^ a + 1 are at most those of n

namespace OMA.P_Erdos1052_twofactor

-- The lemmas up to sum_udiv_eq_prod are copied from the merged root reduction Erdos1052.erdos_1052.R2 (its author's proof of the product formula).

-- Membership in the set of all unitary divisors of n (n itself included).
-- A unitary perfect number is positive and its unitary divisor sum equals 2 * n.
-- Product formula: the unitary divisor sum of n is the product of (1 + p^a) over p^a || n.
-- The factor 1 + 2 ^ a of the product formula divides 2 n, and an odd prime has the same valuation in 2 n and n.
theorem step : ∀ n p : ℕ, Erdos1052.IsUnitaryPerfect n → p.Prime → p ≠ 2 →
    p ∣ 2 ^ n.factorization 2 + 1 →
    (2 ^ n.factorization 2 + 1).factorization p ≤ n.factorization p := by
  intro n p hn hp hp2 hdvd
  obtain ⟨hpos, hsum⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hpos.ne'] at hsum
  have hn0 : n ≠ 0 := hpos.ne'
  by_cases h2 : 2 ∈ n.primeFactors
  · have h1 : 1 + 2 ^ n.factorization 2 ∣ 2 * n := by
      rw [← hsum]
      exact Finset.dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) h2
    rw [add_comm] at h1
    have h3 := (Nat.factorization_le_iff_dvd (by positivity) (by omega : 2 * n ≠ 0)).mpr h1 p
    have hz : (2:ℕ).factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd
      (fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h))
    rw [Nat.factorization_mul (by norm_num) hn0, Finsupp.add_apply, hz, zero_add] at h3
    exact h3
  · have hz : n.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd
      (fun h => h2 (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h, hn0⟩))
    rw [hz] at hdvd
    have hd2 : p ∣ 2 := by simpa using hdvd
    exact absurd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd2) hp2

end OMA.P_Erdos1052_twofactor

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R3_H2_R1.H1 :=
  OMA.P_Erdos1052_twofactor.step
