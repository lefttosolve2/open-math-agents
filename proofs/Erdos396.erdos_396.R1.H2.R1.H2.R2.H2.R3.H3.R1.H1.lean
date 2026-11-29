import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R3_H3_R1

-- Step Erdos396.erdos_396.R1.H2.R1.H2.R2.H2.R3.H3.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R1.H2.R1.H2.R2.H2.R3.H3.R1
-- Credit: @dogaozden

namespace ODStep_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R3_H3_R1_H1

open EuclideanGeometry 
open scoped BigOperators Classical


theorem leaf : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R3_H3_R1.H1 := by
  unfold OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R3_H3_R1.H1
  intro p m hp
  have hf := @Nat.factorization_choose' p m m (2 * m + 1) hp (by
    rw [← two_mul]; exact Nat.lt_succ_of_le (Nat.log_le_self _ _))
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul, hf]
  first
  | (simp only [two_mul, le_refl])
  | (simp only [two_mul]; exact le_rfl)
  | (apply le_of_eq; congr 1; apply Finset.filter_congr; intro r _; rw [two_mul])

end ODStep_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R3_H3_R1_H1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R3_H3_R1.H1 := ODStep_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R3_H3_R1_H1.leaf
