import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R1_H3_R2
import Mathlib

/-!
# Proof of Erdos1052.erdos_1052.R3.H2.R2.H2.R1.H3.R2.H1

Every odd prime factor of a unitary perfect number contributes at least one factor of `2` to
`∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n`.
Credit: @ChristFollower873461, @Salofe (ucnt1052_formula), @DPS0340
-/

open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R1_H3_R2.H1 := by
  intro n hn
  have hpos : 0 < n := hn.2
  have hsum := OMA.R_Erdos1052_erdos_1052_R3_H2_R2.ucnt1052_formula n hn
  have htwo_dvd_O : 2 ^ (n.primeFactors.erase 2).card ∣
      ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) := by
    rw [← Finset.prod_const]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun p hpO => by
      obtain ⟨hp2, hpf⟩ := Finset.mem_erase.mp hpO
      have hodd : Odd p := (Nat.prime_of_mem_primeFactors hpf).odd_of_ne_two hp2
      exact (odd_one.add_odd hodd.pow).two_dvd
  have hO_dvd_all : (∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p)) ∣ 2 * n := by
    rw [← hsum]
    exact Finset.prod_dvd_prod_of_subset (n.primeFactors.erase 2) n.primeFactors _
      (Finset.erase_subset 2 _)
  have hpow_dvd : 2 ^ (n.primeFactors.erase 2).card ∣ 2 * n := htwo_dvd_O.trans hO_dvd_all
  have hle := (Nat.factorization_le_iff_dvd (pow_ne_zero _ (by decide))
    (mul_ne_zero (by decide) hpos.ne')).mpr hpow_dvd 2
  rw [Nat.prime_two.factorization_pow, Finsupp.single_eq_same,
    Nat.factorization_mul (by decide) hpos.ne', Finsupp.add_apply,
    Nat.prime_two.factorization_self] at hle
  omega
