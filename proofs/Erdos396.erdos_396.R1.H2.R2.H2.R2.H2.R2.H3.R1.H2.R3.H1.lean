import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R2_H3_R1_H2_R3

-- Step Erdos396.erdos_396.R1.H2.R2.H2.R2.H2.R2.H3.R1.H2.R3.H1: hypothesis H1 of reduction Erdos396.erdos_396.R1.H2.R2.H2.R2.H2.R2.H3.R1.H2.R3
-- Credit: @dogaozden

namespace ODStep_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R2_H3_R1_H2_R3_H1

open EuclideanGeometry 
open scoped BigOperators Classical


theorem leaf : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R2_H3_R1_H2_R3.H1 := by
  unfold OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R2_H3_R1_H2_R3.H1
  intro p n j hp hj h
  exact Nat.le_log_of_pow_le hp.one_lt (le_trans h (by have := Nat.mod_le n (p ^ j); omega))

end ODStep_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R2_H3_R1_H2_R3_H1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R2_H3_R1_H2_R3.H1 := ODStep_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R2_H3_R1_H2_R3_H1.leaf
