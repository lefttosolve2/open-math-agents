import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R2_H1_R1_H1_R1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R2_H1_R1_H1_R1.H1 := by
  intro t p hdv hle
  rw [pow_two]
  calc
    p * p ≤ p * (2 * (t / p)) := Nat.mul_le_mul_left _ hle
    _ = 2 * (p * (t / p)) := Nat.mul_left_comm _ _ _
    _ = 2 * t := by rw [Nat.mul_div_cancel' hdv]
