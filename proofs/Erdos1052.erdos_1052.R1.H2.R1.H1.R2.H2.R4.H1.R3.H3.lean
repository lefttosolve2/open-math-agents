import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R4_H1_R3
import Mathlib
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (mem_udiv self_mem_udiv proper_eq_erase sum_udiv_eq_sum_proper_add sum_udiv_of_isUnitaryPerfect factorization_of_mem_udiv ppart_ne_zero factorization_ppart primeFactors_ppart ppart_mem_udiv eq_ppart_of_mem_udiv sum_udiv_eq_prod)

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R2.H2.R4.H1.R3.H3: hypothesis H3 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R2.H2.R4.H1.R3
-- H3 := ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
--        ∀ q ∈ n.primeFactors.erase 2,
--          q ^ n.factorization q ∣ ∏ p ∈ n.primeFactors.erase q, (1 + p ^ n.factorization p) ∧
--          1 + q ^ n.factorization q ∣ 2 * (n / q ^ n.factorization q)
--
-- Idea. Write f = n.factorization q and m = n / q ^ f.
-- 1. Product formula. The product of (1 + p ^ n.factorization p) over n.primeFactors is 2 * n.
--    The lemmas are a copy of that file, because a step file can import Mathlib modules only.
-- 2. Split. The factor 1 + q ^ f comes out of the product (Finset.mul_prod_erase):
--    (1 + q ^ f) * R = 2 * n, where R is the product over n.primeFactors.erase q.
--    Also n = q ^ f * m, because q ^ f divides n.
-- 3. Cancel. q ^ f and 1 + q ^ f are coprime. Thus q ^ f divides R, and 1 + q ^ f divides 2 * m.

namespace OMA.Erdos1052Cross

-- Membership in the set of all unitary divisors of n (n itself included).
-- A unitary perfect number is positive and its unitary divisor sum equals 2 * n.
-- Product formula: the unitary divisor sum of n is the product of (1 + p^a) over p^a || n.
-- Balance equation: for a unitary perfect n the product of (1 + p^a) over p^a || n is 2 * n.
private theorem prod_eq_two_mul {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  obtain ⟨hpos, hs⟩ := sum_udiv_of_isUnitaryPerfect h
  rw [← sum_udiv_eq_prod hpos.ne']
  exact hs

/-- A power of q and its successor are coprime. -/
private theorem coprime_pow_add_one (q f : ℕ) : Nat.Coprime (q ^ f) (q ^ f + 1) := by
  apply Nat.coprime_of_dvd
  intro p hp h1 h2
  have h4 : q ^ f % p = 0 := Nat.mod_eq_zero_of_dvd h1
  have h5 : (q ^ f + 1) % p = 0 := Nat.mod_eq_zero_of_dvd h2
  rw [Nat.add_mod, h4, Nat.zero_add, Nat.mod_mod] at h5
  exact hp.ne_one (Nat.dvd_one.mp (Nat.dvd_of_mod_eq_zero h5))

end OMA.Erdos1052Cross

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R4_H1_R3.H3 := by
  intro n hn q hq
  have hqP : q ∈ n.primeFactors := Finset.mem_of_mem_erase hq
  have hqp := Nat.prime_of_mem_primeFactors hqP
  have hdvd : q ^ n.factorization q ∣ n := by
    rw [← Nat.factorization_le_iff_dvd (pow_ne_zero _ hqp.ne_zero) hn.2.ne',
      Nat.Prime.factorization_pow hqp, Finsupp.single_le_iff]
  set f := n.factorization q with hf
  set m := n / q ^ f with hm
  have hnq : n = q ^ f * m := (Nat.mul_div_cancel' hdvd).symm
  set R := ∏ p ∈ n.primeFactors.erase q, (1 + p ^ n.factorization p) with hR
  have hsplit : (1 + q ^ f) * R = 2 * n := by
    rw [hR]
    exact (Finset.mul_prod_erase _ (fun p => 1 + p ^ n.factorization p) hqP).trans
      (OMA.Erdos1052Cross.prod_eq_two_mul hn)
  have hc : Nat.Coprime (q ^ f) (1 + q ^ f) := by
    rw [Nat.add_comm]
    exact OMA.Erdos1052Cross.coprime_pow_add_one _ _
  refine ⟨?_, ?_⟩
  · refine (hc.dvd_mul_left).mp ?_
    rw [hsplit]
    exact dvd_mul_of_dvd_right hdvd 2
  · refine (hc.symm.dvd_mul_right).mp ?_
    have h2 : 2 * m * q ^ f = 2 * n := by rw [hnq]; ring
    rw [h2, ← hsplit]
    exact dvd_mul_right _ _
