import OMAReductions.R_Erdos1052_erdos_1052_R5_H2_R5

-- The balance equation prod_eq_two_mul (unitary divisor sum product formula) is cited from the root
-- reduction Erdos1052.erdos_1052.R5, an imported ancestor of this step. This file used to carry a copy of it
-- from fast-1 (PieLord757/claude-code), notes/reuse-library/fast1-e1052-odd-primes-le-v2.lean.

open Finset

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R5_H2_R5.H2 := by
  intro n hn hcard q hq
  have hpos : 0 < n := hn.2
  have heq := OMA.R_Erdos1052_erdos_1052_R5.prod_eq_two_mul hn
  have hqPF : q ∈ n.primeFactors := Finset.mem_of_mem_erase hq
  have hq2 : q ≠ 2 := Finset.ne_of_mem_erase hq
  obtain ⟨r, hrE, hrq⟩ := Finset.exists_mem_ne (by omega : 1 < (n.primeFactors.erase 2).card) q
  have hrPF : r ∈ n.primeFactors := Finset.mem_of_mem_erase hrE
  have hr2 : r ≠ 2 := Finset.ne_of_mem_erase hrE
  have hrq' : r ∈ n.primeFactors.erase q := Finset.mem_erase.2 ⟨hrq, hrPF⟩
  rw [← Finset.mul_prod_erase _ _ hqPF, ← Finset.mul_prod_erase _ _ hrq'] at heq
  have hrp := Nat.prime_of_mem_primeFactors hrPF
  obtain ⟨t, ht⟩ : 2 ∣ 1 + r ^ n.factorization r := by
    obtain ⟨k, hk⟩ := (hrp.odd_of_ne_two hr2).pow (n := n.factorization r)
    exact ⟨k + 1, by omega⟩
  set X := ∏ x ∈ (n.primeFactors.erase q).erase r, (1 + x ^ n.factorization x)
  have hdvdn : 1 + q ^ n.factorization q ∣ n := by
    refine ⟨t * X, ?_⟩
    have : 2 * n = 2 * ((1 + q ^ n.factorization q) * (t * X)) := by
      rw [← heq, ht]; ring
    omega
  have hQdvd : q ^ n.factorization q ∣ n := Nat.ordProj_dvd n q
  have hcop : Nat.Coprime (1 + q ^ n.factorization q) (q ^ n.factorization q) :=
    Nat.coprime_add_self_left.2 (Nat.coprime_one_left _)
  have h3 : 1 + q ^ n.factorization q ∣ q ^ n.factorization q * (n / q ^ n.factorization q) := by
    rw [Nat.mul_div_cancel' hQdvd]; exact hdvdn
  exact hcop.dvd_of_dvd_mul_left h3
