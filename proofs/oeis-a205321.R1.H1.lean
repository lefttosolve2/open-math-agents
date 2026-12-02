import OMAReductions.R_oeis_a205321_R1

-- Credit: @dogaozden

open OMA.S_oeis_a205321 in
theorem OMA.R_oeis_a205321_R1.H1_holds : OMA.R_oeis_a205321_R1.H1 := by
  intro n hn
  interval_cases n
  · intro h; omega
  · intro _; exact ⟨0, by norm_num, by norm_num⟩
  · intro _; exact ⟨11, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, by norm_num, by norm_num⟩
  · intro _; exact ⟨11, by norm_num, by norm_num⟩
  · intro _; exact ⟨4, by norm_num, by norm_num⟩
  · intro _; exact ⟨11, by norm_num, by norm_num⟩
  · intro _; exact ⟨13, by norm_num, by norm_num⟩
  · intro _; exact ⟨116, by norm_num, by norm_num⟩
  · intro _; exact ⟨34, by norm_num, by norm_num⟩
  · intro _; exact ⟨14, by norm_num, by norm_num⟩
  · intro _; exact ⟨241, by norm_num, by norm_num⟩
  · intro _; exact ⟨44, by norm_num, by norm_num⟩
