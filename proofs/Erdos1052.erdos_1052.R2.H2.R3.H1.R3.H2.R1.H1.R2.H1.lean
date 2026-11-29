import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H2_R1_H1_R2
import Mathlib

/-!
# Proof of Erdos1052.erdos_1052.R2.H2.R3.H1.R3.H2.R1.H1.R2.H1

Credit: @DPS0340
-/

namespace W24P_Erdos1052_R2H2R3H1R3H2R1H1R2H1

open scoped BigOperators

theorem sol : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H2_R1_H1_R2.H1 := by
  intro c a S hodd ha _hS heq
  have h2a_ne : 2 ^ a ≠ 0 := by positivity
  have hc_ne : c ≠ 0 := hodd.pos.ne'
  have h2ac_ne : 2 ^ a * c ≠ 0 := Nat.mul_ne_zero h2a_ne hc_ne
  have h2mem : 2 ∈ (2 ^ a * c).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) c, h2ac_ne⟩
  have hnot2c : ¬ 2 ∣ c := fun h => (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr h)
  have hfac2 : (2 ^ a * c).factorization 2 = a := by
    rw [Nat.factorization_mul h2a_ne hc_ne, Finsupp.coe_add, Pi.add_apply,
        Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
        Nat.prime_two.factorization_self,
        Nat.factorization_eq_zero_of_not_dvd hnot2c]
    ring
  have hdvd_lhs : 2 ^ a + 1 ∣
      (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) * (∏ p ∈ S, (1 + p)) := by
    have h1 := Finset.dvd_prod_of_mem (fun p => 1 + p ^ (2 ^ a * c).factorization p) h2mem
    rw [hfac2, add_comm] at h1
    exact dvd_mul_of_dvd_left h1 _
  rw [heq] at hdvd_lhs
  have hrhs : (2 * (2 ^ a * c)) * (∏ p ∈ S, p) = 2 ^ (a + 1) * (c * ∏ p ∈ S, p) := by
    rw [pow_succ']; ring
  rw [hrhs] at hdvd_lhs
  have hodd_seed : Odd (2 ^ a + 1) := (even_two.pow_of_ne_zero (by omega)).add_one
  have hcop : Nat.Coprime (2 ^ a + 1) (2 ^ (a + 1)) :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr
      (fun h => (Nat.not_even_iff_odd.mpr hodd_seed) (even_iff_two_dvd.mpr h))).symm.pow_right (a + 1)
  exact hcop.dvd_of_dvd_mul_left hdvd_lhs

end W24P_Erdos1052_R2H2R3H1R3H2R1H1R2H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H2_R1_H1_R2.H1 :=
  W24P_Erdos1052_R2H2R3H1R3H2R1H1R2H1.sol
