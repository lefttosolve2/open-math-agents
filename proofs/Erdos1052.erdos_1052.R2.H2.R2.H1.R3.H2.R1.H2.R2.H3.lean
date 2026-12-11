import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H2_R1_H2_R2
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H2_R1_H2_R2.H3 := by
  intro a ha
  obtain ⟨k, rfl⟩ : ∃ k, a = k + 1 := ⟨a - 1, by omega⟩
  constructor
  · apply Nat.factorization_eq_zero_of_not_dvd
    rw [pow_succ]
    omega
  · exact ⟨2 ^ k, by ring⟩
