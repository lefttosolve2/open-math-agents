import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R1_H1_R1

-- Step Erdos1052.erdos_1052.R2.H2.R3.H2.R2.H2.R1.H1.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R2.H2.R3.H2.R2.H2.R1.H1.R1
-- Credit: @dogaozden

namespace ODStep_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R1_H1_R1_H2

open EuclideanGeometry 
open scoped BigOperators Classical

theorem leaf : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R1_H1_R1.H2 := by
  unfold OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R1_H1_R1.H2
  intro n hn
  rw [← Nat.support_factorization]
  exact Nat.factorization_prod_pow_eq_self hn.ne'

end ODStep_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R1_H1_R1_H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R1_H1_R1.H2 := ODStep_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R1_H1_R1_H2.leaf
