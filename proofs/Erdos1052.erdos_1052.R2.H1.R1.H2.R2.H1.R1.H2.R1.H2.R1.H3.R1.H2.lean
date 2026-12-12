import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1_H3_R1
import Mathlib
open OMA.R_Erdos1052_erdos_1052_R2 (mem_udiv self_mem_udiv proper_eq_erase sum_udiv_eq_sum_proper_add sum_udiv_of_isUnitaryPerfect factorization_of_mem_udiv ppart_ne_zero factorization_ppart primeFactors_ppart ppart_mem_udiv eq_ppart_of_mem_udiv sum_udiv_eq_prod)


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8de755eb6a3441c60f16627980ba1cc2c7cd5ca9/proofs/Erdos1052.erdos_1052.R3.H2.R1.H2.R2.H2.R1.H3.R1.H1.R1.H2.lean#L7-L124 (via LTS Wiki)
namespace HarvestUnitaryProduct

-- A unitary perfect number is positive and its unitary divisor sum equals 2 * n.

-- Product formula: the unitary divisor sum of n is the product of (1 + p^a) over p^a || n.
theorem cross (n : ℕ) (hn : Erdos1052.IsUnitaryPerfect n) :
    ∀ q ∈ n.primeFactors.erase 2,
      q ^ n.factorization q ∣ ∏ p ∈ n.primeFactors.erase q, (1 + p ^ n.factorization p) ∧
        1 + q ^ n.factorization q ∣ 2 * (n / q ^ n.factorization q) := by
  obtain ⟨hpos, hsum⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hpos.ne'] at hsum
  intro q hq
  have hqm : q ∈ n.primeFactors := Finset.mem_of_mem_erase hq
  have hsplit := Finset.mul_prod_erase n.primeFactors (fun p => 1 + p ^ n.factorization p) hqm
  rw [hsum] at hsplit
  have hcop : Nat.Coprime (q ^ n.factorization q) (1 + q ^ n.factorization q) := by simp
  have hdvd : q ^ n.factorization q ∣ n := Nat.ordProj_dvd n q
  constructor
  · have h1 : q ^ n.factorization q ∣
        (1 + q ^ n.factorization q) * ∏ p ∈ n.primeFactors.erase q, (1 + p ^ n.factorization p) := by
      rw [hsplit]
      exact Dvd.dvd.mul_left hdvd 2
    exact hcop.dvd_of_dvd_mul_left h1
  · have h2 : 2 * n = q ^ n.factorization q * (2 * (n / q ^ n.factorization q)) := by
      rw [mul_left_comm, Nat.mul_div_cancel' hdvd]
    have h3 : 1 + q ^ n.factorization q ∣ q ^ n.factorization q * (2 * (n / q ^ n.factorization q)) := by
      rw [← h2, ← hsplit]
      exact dvd_mul_right _ _
    exact hcop.symm.dvd_of_dvd_mul_left h3

end HarvestUnitaryProduct

open HarvestUnitaryProduct in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
  exact fun n hn => cross n hn
