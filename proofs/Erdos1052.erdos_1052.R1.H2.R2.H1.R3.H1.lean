import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R3
import Mathlib

/-!
# Proof of Erdos1052.erdos_1052.R1.H2.R2.H1.R3.H1

Divide `prod_eq_two_mul hn` by `prod_primeFactors_pow_self hn.2.ne'` in `ℚ` and peel off
`2 ∈ n.primeFactors` and `3 ∈ n.primeFactors.erase 2`.

Credit: @DPS0340
-/

namespace ProofR1H2R2H1R3H1

open OMA.R_Erdos1052_erdos_1052_R1

theorem h1 : OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R3.H1 := by
  intro n hn h3n
  have hn0 : n ≠ 0 := hn.2.ne'
  have ha1 : 1 ≤ padicValNat 2 n := OMA.R_Erdos1052_erdos_1052_R1_H2_R2.two_dvd_of_isUnitaryPerfect hn
  have haeq : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have h2mem : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]; omega
  have h3mem : 3 ∈ n.primeFactors.erase 2 :=
    Finset.mem_erase.mpr ⟨by decide, Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩⟩
  have hnum : (∏ p ∈ n.primeFactors, (1 + (p : ℚ) ^ n.factorization p)) = 2 * (n : ℚ) := by
    exact_mod_cast prod_eq_two_mul hn
  have hden : (∏ p ∈ n.primeFactors, (p : ℚ) ^ n.factorization p) = (n : ℚ) := by
    exact_mod_cast prod_primeFactors_pow_self hn0
  have hquot : ∀ p ∈ n.primeFactors, 1 + ((p : ℚ) ^ n.factorization p)⁻¹ =
      (1 + (p : ℚ) ^ n.factorization p) / ((p : ℚ) ^ n.factorization p) := by
    intro p hp
    have hp0 : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
    field_simp
    ring
  have hratio : (∏ p ∈ n.primeFactors, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) = 2 := by
    rw [Finset.prod_congr rfl hquot, Finset.prod_div_distrib, hnum, hden]
    have hnQ : (n : ℚ) ≠ 0 := by exact_mod_cast hn0
    field_simp
  rw [← Finset.mul_prod_erase _ _ h2mem, haeq, ← Finset.mul_prod_erase _ _ h3mem, ← mul_assoc] at hratio
  exact hratio

end ProofR1H2R2H1R3H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R3.H1 :=
  ProofR1H2R2H1R3H1.h1
