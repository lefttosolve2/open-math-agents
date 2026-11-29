import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H1_R3_H3_R2

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R3.H1.R3.H3.R2.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R3.H1.R3.H3.R2
-- Credit: @josusanmartin
-- The odd primes whose square divides n are prime factors of n of exponent at least 2, and dropping factors at least 1 can only decrease the product.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H1_R3_H3_R2.H1 := by
  intro n hn S hS hprod
  have hn0 : n ≠ 0 := by have := hn.2; omega
  have hsub : S ⊆ n.primeFactors.erase 2 := by
    intro p hp
    obtain ⟨hpp, hp2, hdvd⟩ := (hS p).mp hp
    refine Finset.mem_erase.mpr ⟨hp2, Nat.mem_primeFactors.mpr ⟨hpp, ?_, hn0⟩⟩
    exact (dvd_pow_self p (by norm_num)).trans hdvd
  refine ⟨hsub, ?_, ?_⟩
  · intro z hz
    obtain ⟨hzp, _, hdvd⟩ := (hS z).mp hz
    exact (hzp.pow_dvd_iff_le_factorization hn0).mp hdvd
  · refine lt_of_le_of_lt ?_ hprod
    apply Finset.prod_le_prod_of_subset_of_one_le hsub
    · intro i _
      positivity
    · intro i _ _
      have : (0 : ℚ) ≤ ((i : ℚ) ^ n.factorization i)⁻¹ := by positivity
      linarith
