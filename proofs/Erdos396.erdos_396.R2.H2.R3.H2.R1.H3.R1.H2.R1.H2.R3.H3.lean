import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R1_H3_R1_H2_R1_H2_R3

-- Credit: @webtrading111

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R1_H3_R1_H2_R1_H2_R3.H3 := by
  intro n p i hip hin ⟨k, hk⟩
  have h : n = p * k + i := by omega
  rw [h, Nat.mul_add_mod, Nat.mod_eq_of_lt hip]
