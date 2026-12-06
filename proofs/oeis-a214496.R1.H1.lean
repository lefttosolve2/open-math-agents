import OMAReductions.R_oeis_a214496_R1

/-!
# Step `oeis-a214496.R1.H1`

Explicit twin-prime witnesses `k = 1, 3, 3, 7, 21, 29, 113, 31` for `n = 1, ..., 8`.
-/

theorem OMA.solution : OMA.R_oeis_a214496_R1.H1 := by
  intro n hhi hpos
  interval_cases n
  · exact ⟨1, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by decide, by norm_num, by norm_num⟩
  · exact ⟨21, by decide, by norm_num, by norm_num⟩
  · exact ⟨29, by decide, by norm_num, by norm_num⟩
  · exact ⟨113, by decide, by norm_num, by norm_num⟩
  · exact ⟨31, by decide, by norm_num, by norm_num⟩
