import OMAReductions.R_oeis_a084743_R1

theorem OMA.solution : OMA.R_oeis_a084743_R1.H1 := by
  unfold OMA.R_oeis_a084743_R1.H1
  intro n h1 h4
  interval_cases n
  · exact ⟨1, le_rfl, by norm_num⟩
  · exact ⟨1, le_rfl, by norm_num⟩
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact ⟨1, le_rfl, by norm_num⟩
