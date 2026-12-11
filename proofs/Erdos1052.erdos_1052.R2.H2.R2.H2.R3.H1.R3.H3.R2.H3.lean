import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R3_H1_R3_H3_R2
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R3_H1_R3_H3_R2.H3 := by
  intro a ha
  have he : Even (2 ^ a) := (Nat.even_pow' (by omega)).mpr even_two
  refine ⟨Nat.factorization_eq_zero_of_not_dvd ?_, he.add_one⟩
  rw [add_comm, ← even_iff_two_dvd]
  exact Nat.not_even_iff_odd.mpr he.add_one
