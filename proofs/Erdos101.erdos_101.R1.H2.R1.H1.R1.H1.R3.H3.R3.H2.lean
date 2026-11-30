-- Step Erdos101.erdos_101.R1.H2.R1.H1.R1.H1.R3.H3.R3.H2
-- Credit: @filandra (clone of merged proof of Erdos101.erdos_101.R1.H2.R1.H2.R3.H2.R1.H2.R3.H1)

import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H1_R1_H1_R3_H3_R3

/-! An irreducible polynomial is nonzero; the degree bound is arithmetic. -/

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R1_H1_R3_H3_R3.H2 := by
  intro F hF h2
  exact ⟨hF.ne_zero, by omega⟩
