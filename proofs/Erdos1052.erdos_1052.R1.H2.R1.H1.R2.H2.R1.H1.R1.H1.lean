import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R1_H1_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R2.H2.R1.H1.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R2.H2.R1.H1.R1
-- Credit: @heftystepon123-bit

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R1_H1_R1.H1 := by
  intro n hn S hS q hq hq2 hqS hnp
  have hp := Nat.prime_of_mem_primeFactors hq
  have he : n.factorization q = 1 := by
    have := hp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hq)
    have := mt (hp.pow_dvd_iff_le_factorization hn.2.ne').mpr fun h => hqS ((hS q).mpr ⟨hp, hq2, h⟩)
    omega
  refine ⟨he, (mul_dvd_mul_iff_left two_ne_zero).mp ?_, ?_⟩
  · have hd := Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) hq
    rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn, he, pow_one] at hd
    obtain ⟨k, hk⟩ := hp.odd_of_ne_two hq2
    rwa [show 2 * ((q + 1) / 2) = 1 + q by omega]
  · by_contra hlt
    have := hp.two_le
    interval_cases q <;> first | exact hq2 rfl | exact hnp (by decide) | exact absurd hp (by decide)
