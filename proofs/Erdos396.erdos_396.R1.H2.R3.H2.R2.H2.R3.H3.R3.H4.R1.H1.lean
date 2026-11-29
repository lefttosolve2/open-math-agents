import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R3_H3_R3_H4_R1

-- Step Erdos396.erdos_396.R1.H2.R3.H2.R2.H2.R3.H3.R3.H4.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R1.H2.R3.H2.R2.H2.R3.H3.R3.H4.R1
-- Credit: @dogaozden

namespace ODStep_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R3_H3_R3_H4_R1_H1

open EuclideanGeometry 
open scoped BigOperators Classical


theorem leaf : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R3_H3_R3_H4_R1.H1 := by
  unfold OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R3_H3_R3_H4_R1.H1
  intro p m hp
  exact (Nat.factorization_def m hp).symm

end ODStep_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R3_H3_R3_H4_R1_H1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R3_H3_R3_H4_R1.H1 := ODStep_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R3_H3_R3_H4_R1_H1.leaf
