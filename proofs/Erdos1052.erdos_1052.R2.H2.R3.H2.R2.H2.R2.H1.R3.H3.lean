import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R2_H1_R3
import Mathlib

/-!
# Proof of Erdos1052.erdos_1052.R2.H2.R3.H2.R2.H2.R2.H1.R3.H3

Credit: @DPS0340
-/

namespace Proof1052R2H2R3H2R2H2R2H1R3H3

theorem h3 : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R2_H1_R3.H3 := by
  intro n ha1 hsum
  have h2mem : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]; omega
  have hdvd2n : 2 ^ n.factorization 2 + 1 ∣ 2 * n := by
    rw [← hsum, add_comm]
    exact Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) h2mem
  have h2mul : 2 * n = 2 ^ (n.factorization 2 + 1) * (n / 2 ^ n.factorization 2) := by
    rw [pow_succ', mul_assoc, Nat.mul_div_cancel' (Nat.ordProj_dvd n 2)]
  rw [h2mul] at hdvd2n
  have hcop : Nat.Coprime (2 ^ n.factorization 2 + 1) (2 ^ (n.factorization 2 + 1)) := by
    apply Nat.Coprime.pow_right
    rw [Nat.coprime_two_right]
    exact (even_two.pow_of_ne_zero (by omega)).add_odd odd_one
  exact hcop.dvd_of_dvd_mul_left hdvd2n

end Proof1052R2H2R3H2R2H2R2H1R3H3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R2_H1_R3.H3 :=
  Proof1052R2H2R3H2R2H2R2H1R3H3.h3
