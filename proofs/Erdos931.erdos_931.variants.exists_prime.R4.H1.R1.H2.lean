import OMAReductions.R_Erdos931_erdos_931_variants_exists_prime_R4_H1_R1
import Mathlib

open Finset

theorem OMA.solution :
    OMA.R_Erdos931_erdos_931_variants_exists_prime_R4_H1_R1.H2 := by
  intro k n m hk hle hwin hsupp
  by_cases hn : n = 0
  · subst n
    have hm : 2 ≤ m := by omega
    exact ⟨2, Nat.prime_two, by omega, hm⟩
  · obtain ⟨q, hqprime, hnq, hq2n⟩ := Nat.exists_prime_lt_and_le_two_mul n hn
    refine ⟨q, hqprime, by omega, ?_⟩
    by_contra hqm
    have hmq : m < q := by omega
    have hqk : k < q := by omega
    have hqmk : q < m + k := by omega
    have hdvd2 : q ∣ ∏ j ∈ Icc 1 k, (m + j) := by
      have hj : q - m ∈ Icc 1 k := by
        rw [mem_Icc]
        omega
      have heq : m + (q - m) = q := by omega
      simpa [heq] using dvd_prod_of_mem (fun j => (m + j)) hj
    have hdvd1 : ¬ q ∣ ∏ i ∈ Icc 1 k, (n + i) := by
      apply Prime.not_dvd_finsetProd hqprime.prime
      intro i hi
      have hi1 : 1 ≤ i := (mem_Icc.mp hi).1
      have hik : i ≤ k := (mem_Icc.mp hi).2
      have hlt : n + i < q := by omega
      have hpos : 0 < n + i := by omega
      intro hd
      have hle' : q ≤ n + i := Nat.le_of_dvd hpos hd
      omega
    exact hdvd1 ((hsupp q hqprime hqk).mpr hdvd2)
