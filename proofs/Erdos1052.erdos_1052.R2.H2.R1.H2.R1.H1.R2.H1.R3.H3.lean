import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H1_R2_H1_R3
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H1_R2_H1_R3.H3 := by
  intro n hn h
  have hsub : n.primeFactors.erase 2 ⊆ n.primeFactors := Finset.erase_subset 2 _
  have h1 : 2 ^ (n.primeFactors.erase 2).card ∣ ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) := by
    rw [← Finset.prod_const]
    apply Finset.prod_dvd_prod_of_dvd
    intro p hp
    have hp2 : p ≠ 2 := Finset.ne_of_mem_erase hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors (hsub hp)
    have hodd : Odd p := hpp.odd_of_ne_two hp2
    have : Odd (p ^ n.factorization p) := hodd.pow
    obtain ⟨k, hk⟩ := this
    exact ⟨k + 1, by omega⟩
  have h2 : ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) ∣ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) :=
    Finset.prod_dvd_prod_of_subset _ _ _ hsub
  rw [h] at h2
  have h3 : 2 ^ (n.primeFactors.erase 2).card ∣ 2 * n := h1.trans h2
  have hne : 2 * n ≠ 0 := by omega
  have := (Nat.prime_two.pow_dvd_iff_le_factorization hne).mp h3
  rw [Nat.factorization_mul (by norm_num) (by omega)] at this
  simp at this
  have h22 : (Nat.factorization 2) 2 = 1 := Nat.Prime.factorization_self Nat.prime_two
  omega
