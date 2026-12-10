import OMAReductions.R_oeis_a075469_R1

/-! Step `oeis-a075469.R1.H1`: for `2 ≤ n ≤ 6` there is `m < n^n` with `n^n - m` and `n^n + m` both
prime.  Explicit witnesses: `1, 4, 15, 42, 7` for `n = 2, …, 6`. -/

theorem OMA.solution : OMA.R_oeis_a075469_R1.H1 := by
  intro n hn2 hn6
  interval_cases n
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩