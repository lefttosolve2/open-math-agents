import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R1_H2_R2_H3_R3

-- Step Erdos101.erdos_101.R3.H2.R2.H2.R1.H2.R2.H3.R3.H1: uniform upper-bound summation.
-- Credit: @synrize
-- The sum of the constant upper bound M over I is M * I.card, and each term is at most M.

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R1_H2_R2_H3_R3.H1 := by
  intro I f M h
  have h' : ∑ i ∈ I, f i ≤ I.card * M := by
    simpa [nsmul_eq_mul] using Finset.sum_le_card_nsmul I f M h
  simpa [mul_comm] using h'
