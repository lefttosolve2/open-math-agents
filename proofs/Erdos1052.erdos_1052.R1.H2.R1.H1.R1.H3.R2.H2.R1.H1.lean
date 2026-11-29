import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R2_H2_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R2.H2.R1.H1
-- Credit: @trnorga

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R2_H2_R1.H1 := by
  intro p hp h3
  have hodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h
    · omega
    · exact h
  have hne : 1 + p ≠ 0 := by omega
  refine ⟨(Nat.prime_two.dvd_iff_one_le_factorization hne).1 (by omega), fun h4 => ?_, fun h4 => ?_⟩
  · exact (Nat.prime_two.pow_dvd_iff_le_factorization hne).1 (show 2 ^ 2 ∣ 1 + p by omega)
  · rw [show 1 + p = 2 * ((1 + p) / 2) by omega, Nat.factorization_mul two_ne_zero (by omega),
      Finsupp.add_apply, Nat.Prime.factorization_self Nat.prime_two,
      Nat.factorization_eq_zero_of_not_dvd (by omega)]
