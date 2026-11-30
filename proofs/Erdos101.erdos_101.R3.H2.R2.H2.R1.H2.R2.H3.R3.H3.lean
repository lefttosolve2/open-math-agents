import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R1_H2_R2_H3_R3

-- Step Erdos101.erdos_101.R3.H2.R2.H2.R1.H2.R2.H3.R3.H3: a non-degenerate affine point differs from a.
-- Credit: @synrize
-- a + c * (b - a) = a forces c * (b - a) = 0; with c != 0 this gives b = a, contradicting a != b.

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R1_H2_R2_H3_R3.H3 := by
  intro a b hab c hc h
  have h' : c • (b - a) = 0 := by
    have := congrArg (fun x => x - a) h
    simpa using this
  rcases smul_eq_zero.mp h' with hc0 | hba
  · exact hc hc0
  · exact hab (sub_eq_zero.mp hba).symm
