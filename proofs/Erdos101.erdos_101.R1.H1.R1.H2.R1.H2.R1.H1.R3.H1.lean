import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H2_R1_H1_R3

open Finset in
theorem OMA.solution :
    OMA.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H2_R1_H1_R3.H1 := by
  intro I f M h
  calc ∑ i ∈ I, f i ≤ ∑ _i ∈ I, M := sum_le_sum (fun i hi => h i hi)
    _ = M * I.card := by rw [sum_const, smul_eq_mul, mul_comm]
