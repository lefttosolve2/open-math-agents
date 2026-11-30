import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R3_H2_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R3_H2_R2.H3 := by
  intro a ha
  have ho : Odd (2 ^ a + 1) := Even.add_one (Nat.even_pow.mpr ⟨even_two, by omega⟩)
  refine ⟨Nat.factorization_eq_zero_of_not_dvd ?_, ho⟩
  rw [add_comm, ← even_iff_two_dvd, Nat.not_even_iff_odd]
  exact ho
