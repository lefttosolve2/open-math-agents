import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R1_H2_R2

-- Step Erdos1052.erdos_1052.R2.H1.R3.H2.R1.H1.R1.H2.R2.H3
-- Credit: @brandgoett2001

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R1_H2_R2.H3 := by
  unfold OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R1_H2_R2.H3
  intro a ha
  have hev : Even (2 ^ a) := Nat.even_pow.mpr ⟨even_two, by omega⟩
  have hodd : Odd (2 ^ a + 1) := hev.add_one
  refine ⟨?_, hodd⟩
  rw [add_comm]
  apply Nat.factorization_eq_zero_of_not_dvd
  intro h
  exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr h)
