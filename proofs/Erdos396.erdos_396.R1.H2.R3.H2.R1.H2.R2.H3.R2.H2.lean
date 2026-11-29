import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R2_H3_R2
import Mathlib.Data.Nat.Basic

-- Step Erdos396.erdos_396.R1.H2.R3.H2.R1.H2.R2.H3.R2.H2
-- Credit: @BobAlex1234

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R2_H3_R2.H2 := by
  intro n p j _ _ hle
  have hmod : n % p ^ j ≤ n := by
    have h := Nat.le_add_right (n % p ^ j) (p ^ j * (n / p ^ j))
    rwa [Nat.mod_add_div] at h
  exact le_trans hle (Nat.mul_le_mul_left 2 hmod)
