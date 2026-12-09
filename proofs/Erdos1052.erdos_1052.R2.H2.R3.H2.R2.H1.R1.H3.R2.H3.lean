import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R1_H3_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R1_H3_R2.H3 := by
  intro a ha
  have h : 2 ^ a % 2 = 0 := Nat.pow_mod 2 a 2 ▸ by simp [Nat.zero_pow (by omega : 0 < a)]
  exact ⟨Nat.factorization_eq_zero_of_not_dvd (by omega), Nat.odd_iff.mpr (by omega)⟩
