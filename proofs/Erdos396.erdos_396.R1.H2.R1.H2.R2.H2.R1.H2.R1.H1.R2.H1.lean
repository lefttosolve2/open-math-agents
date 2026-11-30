import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R2

-- Step Erdos396.erdos_396.R1.H2.R1.H2.R2.H2.R1.H2.R1.H1.R2.H1: hypothesis H1 of reduction Erdos396.erdos_396.R1.H2.R1.H2.R2.H2.R1.H2.R1.H1.R2
-- Credit: @tristan-hull
-- H1 := ∀ x p : ℕ, p ∣ x → p ≤ 2 * (x / p) → p ^ 2 ≤ 2 * x

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R2.H1 := by
  intro x p hdiv hle
  calc
    p ^ 2 = p * p := by rw [pow_two]
    _ ≤ 2 * (x / p) * p := Nat.mul_le_mul_right p hle
    _ = 2 * x := by rw [mul_assoc, Nat.div_mul_cancel hdiv]

