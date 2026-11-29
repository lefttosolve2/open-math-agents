import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R3_H3_R1

-- Step Erdos1052.erdos_1052.R2.H1.R3.H1.R3.H3.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R2.H1.R3.H1.R3.H3.R1
-- Credit: @dogaozden
-- 2^a + 1 is odd and divides the odd part of n, hence n.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R3_H3_R1.H2 := by
  intro n hn ha hdvd
  unfold Erdos1052.IsUnitaryPerfect at hn
  have hn0 : n ≠ 0 := hn.2.ne'
  have hodd : Odd (2 ^ n.factorization 2 + 1) := by
    have he : Even (2 ^ n.factorization 2) := Nat.even_pow.mpr ⟨even_two, by omega⟩
    exact he.add_one
  refine ⟨?_, hodd, Nat.factorization_def n Nat.prime_two⟩
  intro q hq
  rw [Nat.mem_primeFactors] at hq
  obtain ⟨hqp, hqd, -⟩ := hq
  rw [Finset.mem_erase, Nat.mem_primeFactors]
  refine ⟨?_, hqp, dvd_trans hqd (dvd_trans hdvd (Nat.div_dvd_of_dvd (Nat.ordProj_dvd n 2))), hn0⟩
  rintro rfl
  exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr hqd)
