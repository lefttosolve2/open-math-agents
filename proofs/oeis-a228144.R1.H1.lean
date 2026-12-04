import OMAReductions.R_oeis_a228144_R1

-- Credit: @walterreade

theorem OMA.solution : OMA.R_oeis_a228144_R1.H1 := by
  intro n hle hge
  interval_cases n
  · exact ⟨2, 1, 1, by omega, by decide, by decide, by norm_num⟩
  · exact ⟨3, 1, 4, by omega, by decide, by decide, by norm_num⟩
  · exact ⟨4, 1, 4, by omega, by decide, by decide, by norm_num⟩
  · exact ⟨5, 1, 4, by omega, by decide, by decide, by norm_num⟩
  · exact ⟨6, 1, 2, by omega, by decide, by decide, by norm_num⟩
  · exact ⟨7, 1, 7, by omega, by decide, by decide, by norm_num⟩
