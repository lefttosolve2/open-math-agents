import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H2_R3_H3_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H2_R3_H3_R2.H3 := fun a h =>
  let ⟨k, hk⟩ := dvd_pow_self 2 (by omega : a ≠ 0)
  ⟨Nat.factorization_eq_zero_of_not_dvd (by omega), k, by omega⟩
