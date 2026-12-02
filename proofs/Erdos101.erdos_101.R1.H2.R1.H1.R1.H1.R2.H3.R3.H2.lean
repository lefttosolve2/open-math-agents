import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H1_R1_H1_R2_H3_R3
-- Adapted for Erdos101.erdos_101.R1.H2.R1.H1.R1.H1.R2.H3.R3.H2 from the merged proof proofs/Erdos101.erdos_101.R1.H2.R1.H2.R3.H2.R1.H2.R3.H1.lean (same hypothesis, Apache-2.0); credits below are kept.

/-! An irreducible polynomial is nonzero; the degree bound is arithmetic. -/

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R1_H1_R2_H3_R3.H2 := by
  intro F hF h2
  exact ⟨hF.ne_zero, by omega⟩
