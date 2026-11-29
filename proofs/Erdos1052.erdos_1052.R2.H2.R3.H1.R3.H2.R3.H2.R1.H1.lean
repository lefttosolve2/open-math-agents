import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H2_R3_H2_R1

-- Step Erdos1052.erdos_1052.R2.H2.R3.H1.R3.H2.R3.H2.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H2.R3.H1.R3.H2.R3.H2.R1
-- Credit: @dogaozden

namespace ODStep_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H2_R3_H2_R1_H1

open EuclideanGeometry 
open scoped BigOperators Classical


theorem leaf : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H2_R3_H2_R1.H1 := by
  unfold OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H2_R3_H2_R1.H1
  intro S hS a ha b hb hab
  have ha' := Nat.ordProj_mul_ordCompl_eq_self (1 + a) 2
  have hb' := Nat.ordProj_mul_ordCompl_eq_self (1 + b) 2
  rw [hS a ha, mul_one] at ha'
  rw [hS b hb, mul_one] at hb'
  have hab' : (1 + a).factorization 2 = (1 + b).factorization 2 := hab
  have : 1 + a = 1 + b := by rw [← ha', ← hb', hab']
  omega

end ODStep_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H2_R3_H2_R1_H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H2_R3_H2_R1.H1 := ODStep_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H2_R3_H2_R1_H1.leaf
