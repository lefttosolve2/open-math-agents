import OMAReductions.R_oeis_a075469_R1

-- Step oeis-a075469.R1.H1: hypothesis H1 of reduction oeis-a075469.R1
-- Credit: @58trgrgy2s-oss
-- For 2 ≤ n ≤ 6, explicit witnesses m = 1, 4, 15, 42, 7 with n^n ± m prime (norm_num).

theorem OMA.solution : OMA.R_oeis_a075469_R1.H1 := by
  intro n h1 h2
  interval_cases n
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
