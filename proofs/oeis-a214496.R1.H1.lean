import OMAReductions.R_oeis_a214496_R1

-- Credit: @dogaozden

open OMA.S_oeis_a214496 in
theorem OMA.R_oeis_a214496_R1.H1_holds : OMA.R_oeis_a214496_R1.H1 := by
  intro n hn
  interval_cases n
  · intro h; omega
  · intro _; exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨113, by norm_num, by norm_num, by norm_num⟩
  · intro _; exact ⟨31, by norm_num, by norm_num, by norm_num⟩
