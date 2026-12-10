import OMAReductions.R_oeis_a084743_R1

/-! Step `oeis-a084743.R1.H1`: for `1 ≤ n ≤ 4` there is `k ≥ 1` with `n^k + k` prime.

The witnesses are small: `n = 1 ↦ k = 1` gives `2`, `n = 2 ↦ k = 1` gives `3`,
`n = 3 ↦ k = 2` gives `11`, and `n = 4 ↦ k = 1` gives `5`. -/

theorem OMA.solution : OMA.R_oeis_a084743_R1.H1 := by
  intro n hn1 hn4
  interval_cases n
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact ⟨1, by norm_num, by norm_num⟩