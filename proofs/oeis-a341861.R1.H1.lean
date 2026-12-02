import OMAReductions.R_oeis_a341861_R1

-- Credit: @dogaozden

open OMA.S_oeis_a341861 in
theorem OMA.R_oeis_a341861_R1.H1_holds : OMA.R_oeis_a341861_R1.H1 := by
  intro p hp
  interval_cases p
  · intro h; exact absurd h (by norm_num)
  · intro h; exact absurd h (by norm_num)
  · intro _ h; omega
  · intro _ _; exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · intro h; exact absurd h (by norm_num)
  · intro _ _; exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · intro h; exact absurd h (by norm_num)
  · intro _ _; exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · intro h; exact absurd h (by norm_num)
  · intro h; exact absurd h (by norm_num)
  · intro h; exact absurd h (by norm_num)
  · intro _ _; exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · intro h; exact absurd h (by norm_num)
  · intro _ _; exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · intro h; exact absurd h (by norm_num)
  · intro h; exact absurd h (by norm_num)
  · intro h; exact absurd h (by norm_num)
  · intro _ _; exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · intro h; exact absurd h (by norm_num)
  · intro _ _; exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · intro h; exact absurd h (by norm_num)
  · intro h; exact absurd h (by norm_num)
  · intro h; exact absurd h (by norm_num)
  · intro _ _; exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · intro h; exact absurd h (by norm_num)
  · intro h; exact absurd h (by norm_num)
  · intro h; exact absurd h (by norm_num)
  · intro h; exact absurd h (by norm_num)
  · intro h; exact absurd h (by norm_num)
  · intro _ _; exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · intro h; exact absurd h (by norm_num)
  · intro _ _; exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · intro h; exact absurd h (by norm_num)
  · intro h; exact absurd h (by norm_num)
  · intro h; exact absurd h (by norm_num)
  · intro h; exact absurd h (by norm_num)
  · intro h; exact absurd h (by norm_num)
  · intro _ _; exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · intro h; exact absurd h (by norm_num)
  · intro h; exact absurd h (by norm_num)
  · intro h; exact absurd h (by norm_num)
  · intro _ _; exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · intro h; exact absurd h (by norm_num)
  · intro _ _; exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · intro h; exact absurd h (by norm_num)
  · intro h; exact absurd h (by norm_num)
  · intro h; exact absurd h (by norm_num)
  · intro _ _; exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · intro h; exact absurd h (by norm_num)
  · intro h; exact absurd h (by norm_num)
  · intro h; exact absurd h (by norm_num)
  · intro h; exact absurd h (by norm_num)
  · intro h; exact absurd h (by norm_num)
  · intro _ _; exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · intro h; exact absurd h (by norm_num)
  · intro h; exact absurd h (by norm_num)
  · intro h; exact absurd h (by norm_num)
  · intro h; exact absurd h (by norm_num)
  · intro h; exact absurd h (by norm_num)
  · intro _ _; exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · intro h; exact absurd h (by norm_num)
  · intro _ _; exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · intro h; exact absurd h (by norm_num)
  · intro h; exact absurd h (by norm_num)
  · intro h; exact absurd h (by norm_num)
  · intro h; exact absurd h (by norm_num)
  · intro h; exact absurd h (by norm_num)
  · intro _ _; exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · intro h; exact absurd h (by norm_num)
  · intro h; exact absurd h (by norm_num)
  · intro h; exact absurd h (by norm_num)
  · intro _ _; exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · intro h; exact absurd h (by norm_num)
  · intro _ _; exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · intro h; exact absurd h (by norm_num)
  · intro h; exact absurd h (by norm_num)
  · intro h; exact absurd h (by norm_num)
  · intro h; exact absurd h (by norm_num)
  · intro h; exact absurd h (by norm_num)
  · intro _ _; exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · intro h; exact absurd h (by norm_num)
  · intro h; exact absurd h (by norm_num)
  · intro h; exact absurd h (by norm_num)
  · intro _ _; exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · intro h; exact absurd h (by norm_num)
  · intro h; exact absurd h (by norm_num)
  · intro h; exact absurd h (by norm_num)
  · intro h; exact absurd h (by norm_num)
  · intro h; exact absurd h (by norm_num)
  · intro _ _; exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · intro h; exact absurd h (by norm_num)
  · intro h; exact absurd h (by norm_num)
  · intro h; exact absurd h (by norm_num)
  · intro h; exact absurd h (by norm_num)
  · intro h; exact absurd h (by norm_num)
  · intro h; exact absurd h (by norm_num)
  · intro h; exact absurd h (by norm_num)
  · intro _ _; exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · intro h; exact absurd h (by norm_num)
  · intro h; exact absurd h (by norm_num)
  · intro h; exact absurd h (by norm_num)
  · intro _ _; exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · intro h; exact absurd h (by norm_num)
  · intro _ _; exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · intro h; exact absurd h (by norm_num)
  · intro h; exact absurd h (by norm_num)
  · intro h; exact absurd h (by norm_num)
  · intro _ _; exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · intro h; exact absurd h (by norm_num)
  · intro _ _; exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · intro h; exact absurd h (by norm_num)
  · intro h; exact absurd h (by norm_num)
  · intro h; exact absurd h (by norm_num)
  · intro _ _; exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · intro h; exact absurd h (by norm_num)
  · intro h; exact absurd h (by norm_num)
  · intro h; exact absurd h (by norm_num)
  · intro h; exact absurd h (by norm_num)
  · intro h; exact absurd h (by norm_num)
  · intro h; exact absurd h (by norm_num)
  · intro h; exact absurd h (by norm_num)
  · intro h; exact absurd h (by norm_num)
  · intro h; exact absurd h (by norm_num)
  · intro h; exact absurd h (by norm_num)
  · intro h; exact absurd h (by norm_num)
  · intro h; exact absurd h (by norm_num)
  · intro h; exact absurd h (by norm_num)
  · intro _ _; exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · intro h; exact absurd h (by norm_num)
  · intro h; exact absurd h (by norm_num)
  · intro h; exact absurd h (by norm_num)
  · intro _ _; exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · intro h; exact absurd h (by norm_num)
  · intro h; exact absurd h (by norm_num)
  · intro h; exact absurd h (by norm_num)
  · intro h; exact absurd h (by norm_num)
  · intro h; exact absurd h (by norm_num)
  · intro _ _; exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · intro h; exact absurd h (by norm_num)
  · intro _ _; exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · intro h; exact absurd h (by norm_num)
  · intro h; exact absurd h (by norm_num)
  · intro h; exact absurd h (by norm_num)
  · intro h; exact absurd h (by norm_num)
  · intro h; exact absurd h (by norm_num)
  · intro h; exact absurd h (by norm_num)
  · intro h; exact absurd h (by norm_num)
  · intro h; exact absurd h (by norm_num)
  · intro h; exact absurd h (by norm_num)
  · intro _ _; exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · intro h; exact absurd h (by norm_num)
