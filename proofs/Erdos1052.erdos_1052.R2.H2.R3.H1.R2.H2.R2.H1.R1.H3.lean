import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H2_R2_H1_R1
import Mathlib

/-!
# Proof of Erdos1052.erdos_1052.R2.H2.R3.H1.R2.H2.R2.H1.R1.H3

Credit: @DPS0340
-/

namespace Proof1052R2H2R3H1R2H2R2H1R1H3

theorem h3 : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H2_R2_H1_R1.H3 := by
  intro n hpos hprod
  let O := n.primeFactors.erase 2
  have htwo : 2 ^ O.card ∣ ∏ p ∈ O, (1 + p ^ n.factorization p) := by
    rw [← Finset.prod_const]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun p hpO => by
      obtain ⟨hp2, hpf⟩ := Finset.mem_erase.mp hpO
      exact (odd_one.add_odd ((Nat.prime_of_mem_primeFactors hpf).odd_of_ne_two hp2).pow).two_dvd
  have hO_dvd : (∏ p ∈ O, (1 + p ^ n.factorization p)) ∣ 2 * n := by
    rw [← hprod]
    exact Finset.prod_dvd_prod_of_subset O n.primeFactors _ (Finset.erase_subset 2 _)
  have hle := (Nat.factorization_le_iff_dvd (pow_ne_zero _ (by decide))
    (mul_ne_zero (by decide) hpos.ne')).mpr (htwo.trans hO_dvd) 2
  rw [Nat.prime_two.factorization_pow, Finsupp.single_eq_same,
    Nat.factorization_mul (by decide) hpos.ne', Finsupp.add_apply,
    Nat.prime_two.factorization_self] at hle
  dsimp only [O] at hle
  omega

end Proof1052R2H2R3H1R2H2R2H1R1H3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H2_R2_H1_R1.H3 :=
  Proof1052R2H2R3H1R2H2R2H1R1H3.h3
