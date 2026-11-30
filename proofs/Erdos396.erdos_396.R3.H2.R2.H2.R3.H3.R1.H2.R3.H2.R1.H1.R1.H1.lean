import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R3_H3_R1_H2_R3_H2_R1_H1_R1

-- Step Erdos396.erdos_396.R3.H2.R2.H2.R3.H3.R1.H2.R3.H2.R1.H1.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R3.H2.R2.H2.R3.H3.R1.H2.R3.H2.R1.H1.R1
-- Credit: @matheusjunior
-- H1 := ∀ p m r : ℕ, p ≤ 2 * (m / p ^ r % p) → p ^ (r + 1) ≤ 2 * (m % p ^ (r + 1))

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R3_H3_R1_H2_R3_H2_R1_H1_R1.H1 := by
  intro p m r h
  rw [pow_succ]
  rw [← Nat.mod_mul_right_div_self] at h
  calc p ^ r * p ≤ p ^ r * (2 * (m % (p ^ r * p) / p ^ r)) := Nat.mul_le_mul_left _ h
    _ = 2 * (p ^ r * (m % (p ^ r * p) / p ^ r)) := by ring
    _ ≤ 2 * (m % (p ^ r * p)) := Nat.mul_le_mul_left 2 (Nat.mul_div_le _ _)

