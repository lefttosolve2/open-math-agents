import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R1_H2_R1.H3 := by
  intro n p j hp
  have hq : 0 < p ^ j := pow_pos hp j
  have h1 := Nat.div_add_mod n (p ^ j)
  rw [Nat.le_div_iff_mul_le hq]
  constructor
  · intro h
    nlinarith
  · intro h
    nlinarith
