import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R1_H3_R1_H2_R1_H2_R3

-- Credit: @webtrading111

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R1_H3_R1_H2_R1_H2_R3.H2 := by
  intro n p i rfl
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp
  · have h := Nat.div_add_mod n p
    rw [show n - n % p = p * (n / p) by omega, Nat.mul_div_right _ hp]
