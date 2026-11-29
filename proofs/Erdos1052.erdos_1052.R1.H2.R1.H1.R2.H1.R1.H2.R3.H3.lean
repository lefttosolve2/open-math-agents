import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R1_H2_R3
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R2.H1.R1.H2.R3.H3
-- Credit: @Lexovian

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R1_H2_R3.H3 := by
  intro n hn hprod
  have hdvd : 2 ^ (n.primeFactors.erase 2).card ∣ 2 * n := by
    rw [← hprod]
    calc 2 ^ (n.primeFactors.erase 2).card = ∏ _p ∈ n.primeFactors.erase 2, 2 := by
          rw [Finset.prod_const]
      _ ∣ ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) := by
          apply Finset.prod_dvd_prod_of_dvd
          intro p hp
          have hp2 := Finset.ne_of_mem_erase hp
          have hpp := (Nat.mem_primeFactors.1 (Finset.mem_of_mem_erase hp)).1
          have hodd : Odd p := hpp.eq_two_or_odd'.resolve_left hp2
          exact even_iff_two_dvd.1 (Odd.add_odd odd_one hodd.pow)
      _ ∣ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) :=
          Finset.prod_dvd_prod_of_subset _ _ _ (Finset.erase_subset _ _)
  have hle : (n.primeFactors.erase 2).card ≤ padicValNat 2 (2 * n) :=
    (padicValNat_dvd_iff_le (by omega)).1 hdvd
  rw [padicValNat.mul (by norm_num) hn.ne', padicValNat.self (by norm_num)] at hle
  rw [Nat.factorization_def n Nat.prime_two]
  omega
