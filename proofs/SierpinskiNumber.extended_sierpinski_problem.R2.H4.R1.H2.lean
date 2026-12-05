import OMAReductions.R_SierpinskiNumber_extended_sierpinski_problem_R2_H4_R1

-- Credit: @wqty123

theorem OMA.solution : OMA.R_SierpinskiNumber_extended_sierpinski_problem_R2_H4_R1.H2 := by
  intro c hc
  exact OMA.R_SierpinskiNumber_extended_sierpinski_problem_R2.candidate_search_iff c hc
