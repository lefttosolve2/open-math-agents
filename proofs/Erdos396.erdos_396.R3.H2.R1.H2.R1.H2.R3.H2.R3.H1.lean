import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R3_H2_R3

theorem OMA.solution :
    OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R3_H2_R3.H1 := by
  intro n p j hp
  have hm : 0 < p ^ j := Nat.pow_pos hp
  rw [Nat.le_div_iff_mul_le hm]
  calc
    2 * (n / p ^ j) * p ^ j = 2 * ((n / p ^ j) * p ^ j) := by ring
    _ ≤ 2 * n := Nat.mul_le_mul_left 2 (Nat.div_mul_le_self n (p ^ j))
