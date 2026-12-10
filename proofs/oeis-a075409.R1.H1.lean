import OMAReductions.R_oeis_a075409_R1

/-! Step `oeis-a075409.R1.H1`: for `2 ≤ n ≤ 8` there is `m < n!` with `n! - m` and `n! + m` both
prime.  Explicit witnesses `0, 1, 5, 7, 19, 19, 31` for `n = 2, …, 8`. -/

theorem OMA.solution : OMA.R_oeis_a075409_R1.H1 := by
  intro n hn2 hn8
  interval_cases n
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩