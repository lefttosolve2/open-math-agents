import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R2_H3_R3

-- Step Erdos396.erdos_396.R1.H2.R2.H2.R2.H2.R2.H3.R3.H1: hypothesis H1 of reduction Erdos396.erdos_396.R1.H2.R2.H2.R2.H2.R2.H3.R3
-- Credit: @dogaozden

namespace ODStep_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R2_H3_R3_H1

open EuclideanGeometry 
open scoped BigOperators Classical

theorem leaf : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R2_H3_R3.H1 := by
  unfold OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R2_H3_R3.H1
  intro n p j hp
  rw [Nat.le_div_iff_mul_le (pow_pos hp j)]
  have := Nat.div_mul_le_self n (p ^ j)
  rw [mul_assoc]
  omega

end ODStep_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R2_H3_R3_H1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R2_H3_R3.H1 := ODStep_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R2_H3_R3_H1.leaf
