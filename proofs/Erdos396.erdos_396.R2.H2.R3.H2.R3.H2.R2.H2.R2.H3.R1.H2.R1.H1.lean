import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R2_H2_R2_H3_R1_H2_R1

-- Step Erdos396.erdos_396.R2.H2.R3.H2.R3.H2.R2.H2.R2.H3.R1.H2.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R2.H2.R3.H2.R3.H2.R2.H2.R2.H3.R1.H2.R1
-- Credit: @matheusjunior
-- H1 := ∀ n p r : ℕ, n / p ^ (r + 1) = n / p / p ^ r

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R2_H2_R2_H3_R1_H2_R1.H1 := by
  intro n p r
  rw [pow_succ', Nat.div_div_eq_div_mul]

