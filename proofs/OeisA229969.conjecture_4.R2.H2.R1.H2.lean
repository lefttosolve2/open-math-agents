import OMAReductions.R_OeisA229969_conjecture_4_R2_H2_R1

set_option maxRecDepth 9999 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_OeisA229969_conjecture_4_R2_H2_R1.H2 := by
  intro n a b c
  refine ⟨[2, 125, 5, 200, 6, 30, 81, 6, 5, 1, 116, 26, 1, 1, 5, 26, 26, 15, 30, 36, 6, 2, 56, 2, 35, 26, 30, 1, 26, 41, 1, 6, 26, 2, 6, 35, 116, 21, 1, 5, 56, 6, 1, 20, 95, 1, 26, 191, 11, 165, 11, 1, 165, 5, 105, 26, 2, 26, 5, 6, 5, 35, 51, 6, 90, 2, 146, 41, 2, 1, 2, 5, 120, 1, 65, 50, 11, 5, 5, 11, 326, 6, 15, 15, 1, 146, 2, 251, 20, 2, 2, 270, 6, 86, 21, 6, 51, 21, 2, 21].getD ((n - 803) / 5) 0, ?_⟩
  interval_cases n <;> first | omega | norm_num
