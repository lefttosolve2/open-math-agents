import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R2_H3_R2

-- Step Erdos396.erdos_396.R1.H2.R1.H2.R3.H2.R2.H3.R2.H1: hypothesis H1 of reduction Erdos396.erdos_396.R1.H2.R1.H2.R3.H2.R2.H3.R2
-- Credit: @dogaozden

namespace ODStep_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R2_H3_R2_H1

open EuclideanGeometry 
open scoped BigOperators Classical


theorem leaf : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R2_H3_R2.H1 := by
  unfold OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R2_H3_R2.H1
  intro n k p hp hd
  rw [Nat.descFactorial_eq_prod_range] at hd
  obtain ⟨i, hi, hdi⟩ := (Prime.dvd_finset_prod_iff hp.prime _).mp hd
  exact ⟨i, Nat.lt_succ_iff.mp (Finset.mem_range.mp hi), hdi⟩

end ODStep_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R2_H3_R2_H1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R2_H3_R2.H1 := ODStep_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R2_H3_R2_H1.leaf
