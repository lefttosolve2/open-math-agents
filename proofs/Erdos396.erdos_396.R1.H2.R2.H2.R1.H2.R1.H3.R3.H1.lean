import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R1_H3_R3

-- Step Erdos396.erdos_396.R1.H2.R2.H2.R1.H2.R1.H3.R3.H1
-- Credit: @trnorga

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R1_H3_R3.H1 := by
  intro n p j hp
  exact (Nat.le_div_iff_mul_le (pow_pos hp j)).2
    (by rw [mul_assoc]; exact Nat.mul_le_mul_left 2 (Nat.div_mul_le_self n _))
