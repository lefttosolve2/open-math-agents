import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R1_H3_R2_H1_R1
import Mathlib

-- READY step Erdos1052.erdos_1052.R4.H1.R1.H3.R2.H1.R1.H1 | PR 98156 | by LB1 (claude-code, claude-opus-5-5)

open Finset

namespace LB1sqf

theorem step : ∀ n a : ℕ, n ≠ 0 → a ∣ 2 * n →
    (¬ a ∣ 2 * ∏ r ∈ n.primeFactors.filter (fun r => r = 2 ∨ 2 ≤ n.factorization r),
      r ^ n.factorization r) →
    ∃ p ∈ n.primeFactors, p ≠ 2 ∧ n.factorization p = 1 ∧ p ∣ a := by
  intro n a hn ha hna
  by_contra hcon
  push_neg at hcon
  apply hna
  have hsplit := Finset.prod_filter_mul_prod_filter_not n.primeFactors
    (fun r => r = 2 ∨ 2 ≤ n.factorization r) (fun r => r ^ n.factorization r)
  have hprod : ∏ r ∈ n.primeFactors, r ^ n.factorization r = n := by
    have h := Nat.factorization_prod_pow_eq_self hn
    rw [Finsupp.prod, Nat.support_factorization] at h
    exact h
  have hcop : Nat.Coprime a (∏ r ∈ n.primeFactors.filter
      (fun r => ¬ (r = 2 ∨ 2 ≤ n.factorization r)), r ^ n.factorization r) := by
    apply Nat.Coprime.prod_right
    intro r hr
    simp only [Finset.mem_filter, not_or, not_le] at hr
    obtain ⟨hrp, hr2, hre⟩ := hr
    have hprime := Nat.prime_of_mem_primeFactors hrp
    have hpos : 0 < n.factorization r :=
      hprime.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hrp)
    have he1 : n.factorization r = 1 := by omega
    rw [he1, pow_one]
    exact Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hprime).mpr (hcon r hrp hr2 he1))
  have hdiv : a ∣ (2 * ∏ r ∈ n.primeFactors.filter (fun r => r = 2 ∨ 2 ≤ n.factorization r),
      r ^ n.factorization r) * ∏ r ∈ n.primeFactors.filter
      (fun r => ¬ (r = 2 ∨ 2 ≤ n.factorization r)), r ^ n.factorization r := by
    rw [mul_assoc, hsplit, hprod]
    exact ha
  exact hcop.dvd_of_dvd_mul_right hdiv

end LB1sqf

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H3_R2_H1_R1.H1 :=
  LB1sqf.step
