import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H2_R2_H3_R1_H1_R41
import Mathlib
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (mem_udiv self_mem_udiv proper_eq_erase sum_udiv_eq_sum_proper_add sum_udiv_of_isUnitaryPerfect factorization_of_mem_udiv ppart_ne_zero factorization_ppart primeFactors_ppart ppart_mem_udiv eq_ppart_of_mem_udiv sum_udiv_eq_prod prod_eq_two_mul)

-- Step Erdos1052.erdos_1052.R1.H2.R1.H2.R3.H2.R2.H3.R1.H1.R41.H3: Graham's lemma on the largest prime factor of a unitary perfect number.
-- (the balance equation) are copied from the merged proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R4.H2.R41.H2.lean,
-- which reproduces them from weed1231's merged proof and the merged reduction Erdos1052.erdos_1052.R1 by adammcarter.

namespace OMA.JsGrahamTop

-- Membership in the set of all unitary divisors of n (n itself included).
-- A unitary perfect number is positive and its unitary divisor sum equals 2 * n.
-- Product formula: the unitary divisor sum of n is the product of (1 + p^a) over p^a || n.
-- Balance equation: for a unitary perfect n the product of (1 + p^e) over p^e || n is 2 * n.
-- Graham's lemma: the largest prime factor P of a unitary perfect number n divides 2 ^ a + 1
-- or 1 + r ^ e for an odd prime power r ^ e exactly dividing n with e ≥ 2.
-- Proof: P ∣ 2 n = ∏ (1 + q ^ e), so P divides one factor. For a simple odd prime q ≤ P:
-- q = P gives P ∣ 1; q < P gives P ≤ 1 + q ≤ P, so P = 1 + q is even, P = 2, q = 1.
theorem graham {n P : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hP : P ∈ n.primeFactors)
    (hmax : ∀ q ∈ n.primeFactors, q ≤ P) :
    P ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ r ∈ n.primeFactors, r ≠ 2 ∧ 2 ≤ n.factorization r ∧ P ∣ 1 + r ^ n.factorization r := by
  have hPp : P.Prime := Nat.prime_of_mem_primeFactors hP
  have hn0 : n ≠ 0 := hn.2.ne'
  have hdvd : P ∣ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
    rw [prod_eq_two_mul hn]
    exact Dvd.dvd.mul_left (Nat.dvd_of_mem_primeFactors hP) 2
  obtain ⟨q, hq, hPq⟩ := (Prime.dvd_finset_prod_iff hPp.prime _).mp hdvd
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
  by_cases hq2 : q = 2
  · subst hq2
    left
    rw [← Nat.factorization_def n Nat.prime_two, add_comm]
    exact hPq
  · have he1 : 1 ≤ n.factorization q :=
      (hqp.dvd_iff_one_le_factorization hn0).mp (Nat.dvd_of_mem_primeFactors hq)
    by_cases he2 : 2 ≤ n.factorization q
    · exact Or.inr ⟨q, hq, hq2, he2, hPq⟩
    · exfalso
      have he : n.factorization q = 1 := by omega
      rw [he, pow_one] at hPq
      have hqP := hmax q hq
      have hle : P ≤ 1 + q := Nat.le_of_dvd (by omega) hPq
      have hodd : Odd q := hqp.odd_of_ne_two hq2
      rcases Nat.lt_or_ge q P with hlt | hge
      · have hP1 : P = 1 + q := by omega
        have h2P : 2 ∣ P := by
          rcases hodd with ⟨k, hk⟩
          exact ⟨k + 1, by omega⟩
        have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hPp).mp h2P
        have := hqp.two_le
        omega
      · have hqP' : q = P := le_antisymm hqP hge
        subst hqP'
        have h1 : q ∣ 1 := (Nat.dvd_add_right (dvd_refl q)).mp (by rwa [add_comm] at hPq)
        exact hqp.one_lt.ne' (Nat.dvd_one.mp h1)

end OMA.JsGrahamTop

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H2_R2_H3_R1_H1_R41.H3 := by
  intro n P hn hP hmax
  exact OMA.JsGrahamTop.graham hn hP hmax
