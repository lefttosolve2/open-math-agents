import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R2_H3_R2

-- Step Erdos396.erdos_396.R1.H2.R3.H2.R2.H2.R2.H3.R2.H1: hypothesis H1 of reduction Erdos396.erdos_396.R1.H2.R3.H2.R2.H2.R2.H3.R2
-- Credit: @AdrianNO1
-- H1 := ∀ n p j : ℕ, 0 < p → (2 * n) / p ^ j - 2 * (n / p ^ j) ≤ 1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R2_H3_R2.H1 := by
  intro n p j hp
  have hpos : 0 < p ^ j := Nat.pow_pos hp
  have h1 : n < p ^ j * (n / p ^ j + 1) := Nat.lt_mul_div_succ n hpos
  have h2 : 2 * n < p ^ j * (2 * (n / p ^ j) + 2) := by nlinarith
  have h3 : 2 * n / p ^ j < 2 * (n / p ^ j) + 2 := Nat.div_lt_of_lt_mul h2
  omega

