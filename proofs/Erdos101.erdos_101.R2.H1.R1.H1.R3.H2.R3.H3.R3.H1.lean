import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R3_H3_R3

-- Step Erdos101.erdos_101.R2.H1.R1.H1.R3.H2.R3.H3.R3.H1: hypothesis H1 of reduction Erdos101.erdos_101.R2.H1.R1.H1.R3.H2.R3.H3.R3
-- Credit: @josusanmartin
-- Every line of A meets S in exactly four points, so each summand is 4.

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R3_H3_R3.H1 := by
  intro S _ A hA
  rw [Finset.sum_congr rfl (g := fun _ => 4) (fun L hL => ?_)]
  · rw [Finset.sum_const, smul_eq_mul, mul_comm]
  · have h4 := (hA L hL).2
    rw [← Set.ncard_coe_finset]
    convert h4 using 2
    ext x
    simp [and_comm]
