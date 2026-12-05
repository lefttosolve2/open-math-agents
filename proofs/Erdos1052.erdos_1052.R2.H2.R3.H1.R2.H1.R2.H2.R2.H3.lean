import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R2_H2_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R2_H2_R2.H3 := by
  intro a ha
  cases a with
  | zero => omega
  | succ k =>
    rw [pow_succ]
    exact ⟨Nat.factorization_eq_zero_of_not_dvd (by omega), ⟨2 ^ k, by omega⟩⟩
