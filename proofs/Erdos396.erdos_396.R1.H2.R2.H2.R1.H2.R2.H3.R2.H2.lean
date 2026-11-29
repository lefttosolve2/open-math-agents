import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R2_H3_R2

/-!
A power no larger than twice a remainder is no larger than twice the number.
-/

-- Credit: @25wrt2wrbr-max

theorem OMA.solution :
    OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R2_H3_R2.H2 := by
  intro n p j hp hj hle
  exact le_trans hle (Nat.mul_le_mul_left 2 (Nat.mod_le n (p ^ j)))
