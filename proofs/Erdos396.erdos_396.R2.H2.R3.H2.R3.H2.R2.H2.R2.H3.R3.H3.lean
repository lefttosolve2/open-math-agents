import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R2_H2_R2_H3_R3

-- Credit: @webtrading111

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R2_H2_R2_H3_R3.H3 := by
  intro n p i _ _ rfl
  exact ⟨n / p, by have := Nat.div_add_mod n p; omega⟩