import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H1_R3
import Mathlib

/-!
# Proof of Erdos1052.erdos_1052.R1.H2.R1.H2.R3.H1.R3.H1

Divide `prod_eq_two_mul hn` by `prod_primeFactors_pow_self hn.2.ne'` in `ℚ`, peel off `2` and
`3` (`n.factorization 3 = 1` gives `1 + 3⁻¹ = 4/3`), and use `4 ≤ a` (`1 + 2^(-a) ≤ 17/16`)
to bound the remaining product below by `24 / 17`.

Credit: @DPS0340
-/

namespace ProofR1H2R1H2R3H1R3H1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1

theorem h1 : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H1_R3.H1 := by
  intro n hn ha4 h3
  have hn0 : n ≠ 0 := hn.2.ne'
  have haeq : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have h2mem : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]; omega
  have h3mem : 3 ∈ n.primeFactors.erase 2 := by
    refine Finset.mem_erase.mpr ⟨by decide, ?_⟩
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]; omega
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
  rw [← Finset.mul_prod_erase _ _ h2mem, haeq, ← Finset.mul_prod_erase _ _ h3mem, h3, ← mul_assoc] at hratio
  have h43 : (1 : ℚ) + (((3 : ℕ) : ℚ) ^ 1)⁻¹ = 4 / 3 := by norm_num
  rw [h43] at hratio
  have h2le : (1 : ℚ) + ((2 : ℚ) ^ padicValNat 2 n)⁻¹ ≤ 17 / 16 := by
    have hinv := inv_anti₀ (by norm_num : (0 : ℚ) < 2 ^ 4)
      (pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) ha4)
    norm_num at hinv
    linarith
  have hrest_nn : (0 : ℚ) ≤ ∏ p ∈ (n.primeFactors.erase 2).erase 3, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) :=
    Finset.prod_nonneg fun _ _ => by positivity
  refine ⟨hratio, ?_⟩
  nlinarith only [hratio, h2le, hrest_nn]

end ProofR1H2R1H2R3H1R3H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H1_R3.H1 :=
  ProofR1H2R1H2R3H1R3H1.h1
