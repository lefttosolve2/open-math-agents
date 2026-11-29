import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R1_H3_R3
import Mathlib

/-! Proof of the two-adic valuation balance for the unitary divisor product formula. -/

namespace ProofR3H2R1H2R2H2R1H3R3H1

lemma two_factorization_one_add_two_pow {e : ℕ} (he : 1 ≤ e) :
    (1 + 2 ^ e).factorization 2 = 0 := by
  apply Nat.factorization_eq_zero_of_not_dvd
  intro hdvd
  have hpow : 2 ∣ 2 ^ e := dvd_pow_self 2 (by omega)
  have h1 : 2 ∣ (1 + 2 ^ e) - 2 ^ e := Nat.dvd_sub hdvd hpow
  simp at h1

theorem h1 : OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R1_H3_R3.H1 := by
  intro n hn0 hprod
  have hnne : n ≠ 0 := hn0.ne'
  have h2n_val : (2 * n).factorization 2 = 1 + padicValNat 2 n := by
    rw [Nat.factorization_mul (by norm_num) hnne, Finsupp.add_apply,
      Nat.Prime.factorization_self Nat.prime_two, Nat.factorization_def n Nat.prime_two]
  have hlhs_val : (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)).factorization 2 =
      ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 2 := by
    rw [Nat.factorization_prod (fun p _ => by positivity), Finsupp.finsetSum_apply]
  have hdrop2 : ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 2 =
      ∑ p ∈ n.primeFactors.filter (fun p => p ≠ 2),
        (1 + p ^ n.factorization p).factorization 2 := by
    rw [← Finset.sum_filter_add_sum_filter_not n.primeFactors (fun p => p ≠ 2)]
    suffices h0 : ∑ p ∈ n.primeFactors.filter (fun p => ¬ p ≠ 2),
        (1 + p ^ n.factorization p).factorization 2 = 0 by omega
    apply Finset.sum_eq_zero
    intro p hp
    rw [Finset.mem_filter] at hp
    have hp2 : p = 2 := by omega
    subst hp2
    have he1 : 1 ≤ n.factorization 2 := by
      exact Nat.prime_two.factorization_pos_of_dvd hnne
        (Nat.dvd_of_mem_primeFactors hp.1)
    exact two_factorization_one_add_two_pow he1
  have heq_tot : 1 + padicValNat 2 n =
      ∑ p ∈ n.primeFactors.filter (fun p => p ≠ 2),
        (1 + p ^ n.factorization p).factorization 2 := by
    calc
      1 + padicValNat 2 n = (2 * n).factorization 2 := h2n_val.symm
      _ = (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)).factorization 2 := by rw [hprod]
      _ = ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 2 := hlhs_val
      _ = _ := hdrop2
  have hset : n.primeFactors.erase 2 = n.primeFactors.filter (fun p => p ≠ 2) := by
    ext p
    simp [Finset.mem_erase, and_comm]
  rw [hset]
  omega

end ProofR3H2R1H2R2H2R1H3R3H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R1_H3_R3.H1 :=
  ProofR3H2R1H2R2H2R1H3R3H1.h1
