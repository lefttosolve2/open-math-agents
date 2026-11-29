import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R3_H1_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R3_H1_R2.H3 := by
  intro a ha
  have hEven : Even (2 ^ a) :=
    even_iff_two_dvd.mpr (dvd_pow (dvd_refl 2) (by omega))
  have hOdd : Odd (2 ^ a + 1) := Even.add_one hEven
  refine ⟨?_, hOdd⟩
  rw [add_comm]
  exact Nat.factorization_eq_zero_of_not_dvd <| by
    rw [← even_iff_two_dvd, Nat.not_even_iff_odd]
    exact hOdd
