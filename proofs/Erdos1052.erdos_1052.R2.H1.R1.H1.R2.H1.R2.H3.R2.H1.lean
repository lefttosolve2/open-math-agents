import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R2_H3_R2
open OMA.R_Erdos1052_erdos_1052_R2 (mem_udiv self_mem_udiv proper_eq_erase sum_udiv_eq_sum_proper_add sum_udiv_of_isUnitaryPerfect factorization_of_mem_udiv ppart_ne_zero factorization_ppart primeFactors_ppart ppart_mem_udiv eq_ppart_of_mem_udiv sum_udiv_eq_prod)

-- Step Erdos1052.erdos_1052.R2.H1.R1.H1.R2.H1.R2.H3.R2.H1: q ^ 2 divides 2 n, the product of the p ^ e + 1; unless some odd p different from q supplies a factor q, all of q ^ 2 comes from 2 ^ a + 1

namespace OMA.P_Erdos1052_supplier

-- The lemmas up to sum_udiv_eq_prod are copied from the merged root reduction Erdos1052.erdos_1052.R2 (its author's proof of the product formula).

-- Membership in the set of all unitary divisors of n (n itself included).
-- A unitary perfect number is positive and its unitary divisor sum equals 2 * n.
-- Product formula: the unitary divisor sum of n is the product of (1 + p^a) over p^a || n.
-- The product formula for the unitary divisor sum, with the factors written p ^ e + 1.
theorem pf : ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1) = 2 * n := by
  intro n hn
  obtain ⟨hpos, hsum⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hpos.ne'] at hsum
  rw [← hsum]
  exact Finset.prod_congr rfl (fun p _ => add_comm _ _)

-- q ^ 2 divides 2 n, the product of the p ^ e + 1; if no factor with p odd and p ≠ q is divisible by q, then q ^ 2 divides the factor of the prime 2.
theorem supplier : ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ q : ℕ, q.Prime → q ≠ 2 →
    2 ≤ n.factorization q →
    q ^ 2 ∣ 2 ^ n.factorization 2 + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ q ∧ q ∣ 1 + p ^ n.factorization p := by
  intro n hn q hq hq2 hv
  have hpf := pf n hn
  have hn0 : n ≠ 0 := by
    intro h0
    rw [h0] at hv
    simp at hv
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨h1, h2'⟩ := hcon
  have h2 : ∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ q → ¬ q ∣ 1 + p ^ n.factorization p :=
    fun p hp a b c => h2' ⟨p, hp, a, b, c⟩
  have hqn : q ^ 2 ∣ ∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1) := by
    rw [hpf]
    exact Dvd.dvd.mul_left ((hq.pow_dvd_iff_le_factorization hn0).mpr hv) 2
  have hco : Nat.Coprime (q ^ 2) (∏ p ∈ n.primeFactors.erase 2, (p ^ n.factorization p + 1)) := by
    apply Nat.Coprime.pow_left
    apply Nat.Coprime.prod_right
    intro p hp
    rw [hq.coprime_iff_not_dvd]
    intro hd
    have hpm := Finset.mem_of_mem_erase hp
    have hp2 := Finset.ne_of_mem_erase hp
    by_cases hpq : p = q
    · subst hpq
      have hd1 : p ∣ p ^ n.factorization p := dvd_pow_self p (by omega)
      have := (Nat.dvd_add_right hd1).mp hd
      exact hq.one_lt.ne' (Nat.dvd_one.mp this)
    · apply h2 p hpm hp2 hpq
      rw [add_comm]
      exact hd
  have hdv : (∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1)) ∣
      (2 ^ n.factorization 2 + 1) * ∏ p ∈ n.primeFactors.erase 2, (p ^ n.factorization p + 1) := by
    by_cases h2m : 2 ∈ n.primeFactors
    · rw [Finset.mul_prod_erase n.primeFactors (fun p => p ^ n.factorization p + 1) h2m]
    · rw [Finset.erase_eq_of_notMem h2m]
      exact Dvd.intro_left _ rfl
  exact h1 (hco.dvd_of_dvd_mul_right (hqn.trans hdv))

end OMA.P_Erdos1052_supplier

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R2_H3_R2.H1 :=
  OMA.P_Erdos1052_supplier.supplier
