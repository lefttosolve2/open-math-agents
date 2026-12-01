import OMAReductions.R_oeis_a212487_R1

-- Credit: @BerndAureliusBelmont
-- Finite check over 1 ≤ n ≤ 6: the least k > 0 making (5 ^ n + k) 5 ^ n ± 1 a twin prime pair,
-- found by search; primality of each member is checked by norm_num.

theorem OMA.solution : OMA.R_oeis_a212487_R1.H1 := by
  intro n hn h0
  interval_cases n
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨85, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨71, by norm_num, by norm_num, by norm_num⟩
