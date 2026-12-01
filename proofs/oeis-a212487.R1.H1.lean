import OMAReductions.R_oeis_a212487_R1

-- Credit: @dogaozden

open OMA.S_oeis_a212487 in
theorem OMA.R_oeis_a212487_R1.H1_holds : OMA.R_oeis_a212487_R1.H1 := by
  intro n hn
  interval_cases n
  · intro h; omega
  · intro _; exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨85, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨47, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨71, by norm_num, by norm_num, by norm_num⟩
