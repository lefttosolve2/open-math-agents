import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R3_H3_R3

-- Step Erdos396.erdos_396.R1.H2.R3.H2.R1.H2.R3.H3.R3.H2: hypothesis H2 of reduction Erdos396.erdos_396.R1.H2.R3.H2.R1.H2.R3.H3.R3
-- Credit: @dogaozden

namespace ODStep_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R3_H3_R3_H2

open EuclideanGeometry 
open scoped BigOperators Classical

theorem leaf : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R3_H3_R3.H2 := by
  unfold OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R3_H3_R3.H2
  intro n p hp hn j hj
  exact Nat.div_eq_of_lt (Nat.lt_pow_of_log_lt hp.one_lt hj)

end ODStep_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R3_H3_R3_H2

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R3_H3_R3.H2 := ODStep_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R3_H3_R3_H2.leaf
