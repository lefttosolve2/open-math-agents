import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R3_H2_R1_H2_R1

-- Step Erdos1052.erdos_1052.R2.H1.R3.H2.R1.H1.R3.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H1.R3.H2.R1.H1.R3.H2.R1.H2.R1
-- Credit: @rudyschnare-tech
-- H1 := ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n ↔     0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n
--
-- The unitary divisors of n > 0 sum to the product of the 1 + p^a over the prime powers p^a || n
-- (sum_udiv_eq_prod in reduction R2), and they are the proper unitary divisors plus n itself.
-- So the proper ones sum to n exactly when that product is 2n.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R3_H2_R1_H2_R1.H1 := by
  intro n
  constructor
  · intro h
    obtain ⟨hpos, hs⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect h
    exact ⟨hpos, (OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hpos.ne').symm.trans hs⟩
  · rintro ⟨hpos, hprod⟩
    refine ⟨?_, hpos⟩
    have h1 := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_sum_proper_add hpos.ne'
    rw [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hpos.ne', hprod] at h1
    omega
