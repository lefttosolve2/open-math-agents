import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R2_H2_R2

open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R2_H2_R2.H2 := by
  intro I f k hk
  calc
    k * I.card = I.card * k := Nat.mul_comm _ _
    _ = ∑ i ∈ I, k := (Finset.sum_const_nat (fun _ _ => rfl)).symm
    _ ≤ ∑ i ∈ I, f i := Finset.sum_le_sum hk
