import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H2_R1_H1_R3

-- Step Erdos101.erdos_101.R1.H1.R1.H2.R1.H2.R1.H1.R3.H3: hypothesis H3 of reduction Erdos101.erdos_101.R1.H1.R1.H2.R1.H2.R1.H1.R3
-- Credit: @Lexovian

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H2_R1_H1_R3.H3 := by
  intro a b hab c hc h
  have h1 : c • (b - a) = 0 := by
    have h' := congrArg (fun x => x - a) h
    simp only [add_sub_cancel_left, sub_self] at h'
    exact h'
  rcases smul_eq_zero.mp h1 with h2 | h2
  · exact hc h2
  · exact hab (sub_eq_zero.mp h2).symm
