import OMAReductions.R_OeisA229969_conjecture_4_R2_H2_R1

set_option maxRecDepth 9999 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_OeisA229969_conjecture_4_R2_H2_R1.H3 := by
  intro n a b c
  refine ⟨[2, 81, 2, 1, 30, 21, 105, 1, 210, 405, 65, 11, 15, 306, 50, 1, 6, 120, 1, 1, 6, 2, 11, 56, 140, 96, 26, 5, 105, 1, 51, 35, 5, 11, 5, 2, 35, 111, 15, 95, 5, 5, 245, 1, 6, 1, 1, 15, 221, 5, 11, 2, 141, 95, 50, 320, 1, 81, 21, 15, 21, 1, 20, 81, 15, 20, 330, 125, 2, 315, 1, 21, 96, 2, 1, 36, 140, 65, 1, 56, 281, 20, 15, 56, 215, 6, 26, 1, 35, 2, 41, 1, 21, 51, 1, 20, 5, 5, 2, 1].getD ((n - 1303) / 5) 0, ?_⟩
  interval_cases n <;> first | omega | norm_num
