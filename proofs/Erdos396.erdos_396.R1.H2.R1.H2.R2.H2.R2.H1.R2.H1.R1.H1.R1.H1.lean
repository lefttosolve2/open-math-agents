import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R2_H1_R1_H1_R1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R2_H1_R1_H1_R1.H1 := by
  intro t p hdiv hle
  calc
    p ^ 2 = p * p := by rw [pow_two]
    _ ≤ 2 * (t / p) * p := Nat.mul_le_mul_right p hle
    _ = 2 * t := by rw [mul_assoc, Nat.div_mul_cancel hdiv]
