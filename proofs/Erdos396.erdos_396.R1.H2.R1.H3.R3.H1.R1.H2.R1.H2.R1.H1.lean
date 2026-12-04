import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R1_H2_R1_H2_R1

-- Step Erdos396.erdos_396.R1.H2.R1.H3.R3.H1.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R1.H2.R1.H3.R3.H1.R1.H2.R1.H2.R1
-- Credit: @CrimsonSithria
-- H1 := ∀ p n j : ℕ, 0 < p →     (2 * n) / p ^ j - 2 * (n / p ^ j) = if p ^ j ≤ 2 * (n % p ^ j) then 1 else 0

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R1_H2_R1_H2_R1.H1 := by
  intro p n j hp
  simp only [two_mul, Nat.add_div (pow_pos hp j), Nat.add_sub_cancel_left]
