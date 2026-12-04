import OMAReductions.R_oeis_a205321_R1

-- Credit: @walterreade

theorem OMA.solution : OMA.R_oeis_a205321_R1.H1 := by
  intro n hle hge
  interval_cases n
  · exact ⟨0, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by norm_num⟩
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by norm_num⟩
  · exact ⟨13, by norm_num, by norm_num⟩
  · exact ⟨116, by norm_num, by norm_num⟩
  · exact ⟨34, by norm_num, by norm_num⟩
  · exact ⟨14, by norm_num, by norm_num⟩
  · exact ⟨241, by norm_num, by norm_num⟩
  · exact ⟨44, by norm_num, by norm_num⟩
