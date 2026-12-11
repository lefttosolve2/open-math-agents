import OMAReductions.R_OeisA229969_conjecture_4_R2_H2_R1

set_option maxRecDepth 9999 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_OeisA229969_conjecture_4_R2_H2_R1.H1 := by
  intro n a b c
  refine ⟨[2, 1, 20, 156, 6, 1, 26, 15, 1, 21, 56, 75, 2, 5, 2, 6, 35, 260, 2, 1, 11, 26, 15, 35, 1, 6, 41, 90, 15, 6, 2, 1, 56, 5, 26, 36, 11, 75, 50, 1, 6, 56, 5, 90, 75, 50, 1, 11, 95, 36, 1, 2, 15, 15, 35, 35, 15, 1, 21, 1, 51, 5, 20, 11, 140, 2, 15, 15, 26, 11, 95, 11, 6, 105, 1, 1, 5, 26, 35, 26, 21, 105, 5, 140, 36, 125, 86, 1, 2, 11, 735, 21, 11, 35, 1, 11].getD ((n - 323) / 5) 0, ?_⟩
  interval_cases n <;> first | omega | norm_num
