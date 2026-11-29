import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R3_H2_R2

-- Step Erdos1052.erdos_1052.R2.H2.R3.H1.R3.H1.R3.H2.R2.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H2.R3.H1.R3.H1.R3.H2.R2
-- Credit: @dogaozden

namespace ODStep_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R3_H2_R2_H1

open EuclideanGeometry 
open scoped BigOperators Classical


theorem leaf : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R3_H2_R2.H1 := by
  unfold OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R3_H2_R2.H1
  intro n S hn _
  calc (S.filter (fun p => p ∣ n)).card ≤ n.divisors.card := by
        apply Finset.card_le_card
        intro p hp
        exact Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hp).2, hn.ne'⟩
    _ ≤ n := Nat.card_divisors_le_self n

end ODStep_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R3_H2_R2_H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R3_H2_R2.H1 := ODStep_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R3_H2_R2_H1.leaf
