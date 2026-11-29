import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro x p hp hpx
  have hmul : p * (2 * (x / p)) = 2 * x := by
    rw [Nat.mul_left_comm, Nat.mul_div_cancel' hpx]
  rw [Nat.pow_two, ← hmul]
  exact ⟨Nat.mul_le_mul_left p, fun h => Nat.le_of_mul_le_mul_left h hp⟩
