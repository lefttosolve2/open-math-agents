import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R2

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R2.H1 := by
  intro x p hpx hle
  rw [Nat.pow_two]
  calc
    p * p ≤ p * (2 * (x / p)) := Nat.mul_le_mul_left p hle
    _ = 2 * (p * (x / p)) := Nat.mul_left_comm p 2 (x / p)
    _ = 2 * x := by rw [Nat.mul_div_cancel' hpx]
