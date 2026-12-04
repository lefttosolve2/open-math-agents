import OMAReductions.R_oeis_a212488_R1

-- Credit: @walterreade

theorem OMA.solution : OMA.R_oeis_a212488_R1.H1 := by
  intro n hle hgt
  interval_cases n
  · exact ⟨1, by omega, by norm_num, by norm_num⟩
  · exact ⟨11, by omega, by norm_num, by norm_num⟩
  · exact ⟨1, by omega, by norm_num, by norm_num⟩
  · exact ⟨17, by omega, by norm_num, by norm_num⟩
  · exact ⟨85, by omega, by norm_num, by norm_num⟩
