import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R1_H2_R3_H3_R2

-- Step Erdos101.erdos_101.R3.H2.R2.H2.R1.H2.R3.H3.R2.H2: uniform lower-bound summation.
-- Credit: @synrize
-- The cardinality-weighted lower bound is exactly Finset.card_nsmul_le_sum.

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R1_H2_R3_H3_R2.H2 := by
  intro I f k h
  have h' : I.card * k ≤ ∑ i ∈ I, f i := by
    simpa [nsmul_eq_mul] using Finset.card_nsmul_le_sum I f k h
  simpa [mul_comm] using h'
