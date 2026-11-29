import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R3_H3_R3

-- Step Erdos396.erdos_396.R1.H2.R3.H2.R2.H2.R3.H3.R3.H1: hypothesis H1 of reduction Erdos396.erdos_396.R1.H2.R3.H2.R2.H2.R3.H3.R3
-- Credit: @AdrianNO1
-- H1 := ∀ n p j : ℕ, 0 < p → 2 * (n / p ^ j) ≤ (2 * n) / p ^ j

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R3_H3_R3.H1 := by
  intro n p j hp
  have hpos : 0 < p ^ j := Nat.pow_pos hp
  rw [Nat.le_div_iff_mul_le hpos]
  calc 2 * (n / p ^ j) * p ^ j = 2 * (n / p ^ j * p ^ j) := by ring
    _ ≤ 2 * n := Nat.mul_le_mul_left 2 (Nat.div_mul_le_self n (p ^ j))

