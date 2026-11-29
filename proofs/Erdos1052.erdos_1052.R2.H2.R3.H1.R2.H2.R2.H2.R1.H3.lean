import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H2_R2_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H2_R2_H2_R1.H3 := by
  classical
  intro n hn hprod
  have h1_le : ∀ p ∈ n.primeFactors.erase 2, 1 ≤ (1 + p ^ n.factorization p).factorization 2 := by
    intro p hp
    obtain ⟨hp2, hpmem⟩ := Finset.mem_erase.mp hp
    obtain ⟨k, hk⟩ := ((Nat.prime_of_mem_primeFactors hpmem).odd_of_ne_two hp2).pow (n := n.factorization p)
    have hd2 : 2 ^ 1 ∣ 1 + p ^ n.factorization p := ⟨k + 1, by omega⟩
    exact (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp hd2
  have hsum_le : (n.primeFactors.erase 2).card ≤
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 := by
    calc (n.primeFactors.erase 2).card = ∑ _p ∈ n.primeFactors.erase 2, 1 := by simp
      _ ≤ ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 := Finset.sum_le_sum h1_le
  have hsub_sum : ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 ≤
      ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 2 :=
    Finset.sum_le_sum_of_subset (Finset.erase_subset 2 n.primeFactors)
  have hlhs : ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 2 = (2 * n).factorization 2 := by
    rw [← Nat.factorization_prod_apply (fun _ _ => by omega), hprod]
  have hrhs : (2 * n).factorization 2 = n.factorization 2 + 1 := by
    rw [Nat.factorization_mul (by decide) hn.ne', Finsupp.add_apply,
      Nat.prime_two.factorization_self, add_comm]
  omega
