import OMAReductions.R_oeis_a308662_R1

-- Credit: @dogaozden

open OMA.S_oeis_a308662 in
theorem OMA.R_oeis_a308662_R1.H1_holds : OMA.R_oeis_a308662_R1.H1 := by
  intro n hn
  interval_cases n
  · intro h; omega
  · intro _; exact ⟨0, 0, 0, 0, by norm_num⟩
  · intro _; exact ⟨0, 0, 0, (-1 : ℤ), by norm_num⟩
  · intro _; exact ⟨0, 0, (-1 : ℤ), 0, by norm_num⟩
  · intro _; exact ⟨0, 0, (-1 : ℤ), (-1 : ℤ), by norm_num⟩
  · intro _; exact ⟨0, 0, 1, 0, by norm_num⟩
  · intro _; exact ⟨0, 0, 0, 1, by norm_num⟩
  · intro _; exact ⟨1, 0, (-1 : ℤ), (-1 : ℤ), by norm_num⟩
  · intro _; exact ⟨0, 0, (-1 : ℤ), 1, by norm_num⟩
  · intro _; exact ⟨0, 0, 0, (-2 : ℤ), by norm_num⟩
  · intro _; exact ⟨0, 0, 1, 1, by norm_num⟩
  · intro _; exact ⟨0, 0, (-1 : ℤ), (-2 : ℤ), by norm_num⟩
  · intro _; exact ⟨0, 0, (-2 : ℤ), (-1 : ℤ), by norm_num⟩
  · intro _; exact ⟨0, 0, 1, (-2 : ℤ), by norm_num⟩
  · intro _; exact ⟨1, 0, (-1 : ℤ), (-2 : ℤ), by norm_num⟩
  · intro _; exact ⟨0, 0, 2, 0, by norm_num⟩
  · intro _; exact ⟨0, 0, (-2 : ℤ), 1, by norm_num⟩
  · intro _; exact ⟨0, 0, 0, 2, by norm_num⟩
  · intro _; exact ⟨1, 0, 2, 0, by norm_num⟩
  · intro _; exact ⟨0, 0, (-1 : ℤ), 2, by norm_num⟩
  · intro _; exact ⟨0, 0, 2, 1, by norm_num⟩
  · intro _; exact ⟨0, 0, 1, 2, by norm_num⟩
  · intro _; exact ⟨0, 0, 0, (-3 : ℤ), by norm_num⟩
  · intro _; exact ⟨0, 0, 2, (-2 : ℤ), by norm_num⟩
  · intro _; exact ⟨0, 0, (-1 : ℤ), (-3 : ℤ), by norm_num⟩
  · intro _; exact ⟨0, 0, (-3 : ℤ), 0, by norm_num⟩
  · intro _; exact ⟨0, 0, 1, (-3 : ℤ), by norm_num⟩
  · intro _; exact ⟨0, 0, (-2 : ℤ), 2, by norm_num⟩
  · intro _; exact ⟨0, 1, (-1 : ℤ), (-1 : ℤ), by norm_num⟩
  · intro _; exact ⟨0, 1, 1, 0, by norm_num⟩
  · intro _; exact ⟨0, 0, (-3 : ℤ), 1, by norm_num⟩
  · intro _; exact ⟨0, 0, 2, 2, by norm_num⟩
  · intro _; exact ⟨0, 0, (-2 : ℤ), (-3 : ℤ), by norm_num⟩
  · intro _; exact ⟨0, 0, (-3 : ℤ), (-2 : ℤ), by norm_num⟩
  · intro _; exact ⟨0, 0, 0, 3, by norm_num⟩
  · intro _; exact ⟨0, 1, (-1 : ℤ), (-2 : ℤ), by norm_num⟩
  · intro _; exact ⟨0, 0, (-1 : ℤ), 3, by norm_num⟩
  · intro _; exact ⟨0, 1, 1, (-2 : ℤ), by norm_num⟩
  · intro _; exact ⟨0, 0, 1, 3, by norm_num⟩
  · intro _; exact ⟨0, 0, 3, (-2 : ℤ), by norm_num⟩
  · intro _; exact ⟨0, 1, (-2 : ℤ), 1, by norm_num⟩
  · intro _; exact ⟨0, 0, 0, (-4 : ℤ), by norm_num⟩
  · intro _; exact ⟨1, 0, 3, (-2 : ℤ), by norm_num⟩
  · intro _; exact ⟨0, 0, (-1 : ℤ), (-4 : ℤ), by norm_num⟩
  · intro _; exact ⟨0, 0, (-2 : ℤ), 3, by norm_num⟩
  · intro _; exact ⟨0, 0, 1, (-4 : ℤ), by norm_num⟩
  · intro _; exact ⟨0, 0, (-3 : ℤ), (-3 : ℤ), by norm_num⟩
  · intro _; exact ⟨0, 0, 3, 2, by norm_num⟩
  · intro _; exact ⟨0, 0, 2, 3, by norm_num⟩
  · intro _; exact ⟨0, 1, (-3 : ℤ), 0, by norm_num⟩
  · intro _; exact ⟨0, 0, (-4 : ℤ), 1, by norm_num⟩
  · intro _; exact ⟨0, 0, (-2 : ℤ), (-4 : ℤ), by norm_num⟩
  · intro _; exact ⟨0, 0, 3, (-3 : ℤ), by norm_num⟩
  · intro _; exact ⟨0, 0, (-4 : ℤ), (-2 : ℤ), by norm_num⟩
  · intro _; exact ⟨0, 0, 4, (-1 : ℤ), by norm_num⟩
  · intro _; exact ⟨0, 0, 2, (-4 : ℤ), by norm_num⟩
  · intro _; exact ⟨0, 1, (-2 : ℤ), (-3 : ℤ), by norm_num⟩
  · intro _; exact ⟨0, 0, 0, 4, by norm_num⟩
  · intro _; exact ⟨0, 0, (-3 : ℤ), 3, by norm_num⟩
  · intro _; exact ⟨0, 0, (-1 : ℤ), 4, by norm_num⟩
  · intro _; exact ⟨0, 1, (-1 : ℤ), 3, by norm_num⟩
  · intro _; exact ⟨0, 0, 1, 4, by norm_num⟩
  · intro _; exact ⟨0, 1, 1, 3, by norm_num⟩
  · intro _; exact ⟨0, 1, 3, (-2 : ℤ), by norm_num⟩
  · intro _; exact ⟨0, 0, 3, 3, by norm_num⟩
  · intro _; exact ⟨0, 0, (-3 : ℤ), (-4 : ℤ), by norm_num⟩
  · intro _; exact ⟨0, 0, 0, (-5 : ℤ), by norm_num⟩
  · intro _; exact ⟨0, 0, (-2 : ℤ), 4, by norm_num⟩
  · intro _; exact ⟨0, 0, (-1 : ℤ), (-5 : ℤ), by norm_num⟩
  · intro _; exact ⟨0, 0, 4, 2, by norm_num⟩
  · intro _; exact ⟨0, 0, 1, (-5 : ℤ), by norm_num⟩
  · intro _; exact ⟨0, 0, 2, 4, by norm_num⟩
  · intro _; exact ⟨0, 0, (-5 : ℤ), (-1 : ℤ), by norm_num⟩
  · intro _; exact ⟨1, 0, 1, (-5 : ℤ), by norm_num⟩
  · intro _; exact ⟨0, 0, 4, (-3 : ℤ), by norm_num⟩
  · intro _; exact ⟨0, 1, (-2 : ℤ), (-4 : ℤ), by norm_num⟩
  · intro _; exact ⟨0, 0, (-2 : ℤ), (-5 : ℤ), by norm_num⟩
  · intro _; exact ⟨0, 1, (-4 : ℤ), (-2 : ℤ), by norm_num⟩
  · intro _; exact ⟨0, 0, (-4 : ℤ), 3, by norm_num⟩
  · intro _; exact ⟨0, 0, (-5 : ℤ), (-2 : ℤ), by norm_num⟩
  · intro _; exact ⟨0, 0, 2, (-5 : ℤ), by norm_num⟩
  · intro _; exact ⟨0, 0, (-3 : ℤ), 4, by norm_num⟩
  · intro _; exact ⟨0, 0, 5, (-1 : ℤ), by norm_num⟩
  · intro _; exact ⟨0, 1, (-1 : ℤ), 4, by norm_num⟩
  · intro _; exact ⟨1, 0, (-3 : ℤ), 4, by norm_num⟩
  · intro _; exact ⟨0, 0, (-4 : ℤ), (-4 : ℤ), by norm_num⟩
  · intro _; exact ⟨0, 0, 0, 5, by norm_num⟩
  · intro _; exact ⟨0, 0, 3, 4, by norm_num⟩
  · intro _; exact ⟨0, 0, (-1 : ℤ), 5, by norm_num⟩
  · intro _; exact ⟨0, 0, 5, (-2 : ℤ), by norm_num⟩
  · intro _; exact ⟨0, 0, 1, 5, by norm_num⟩
  · intro _; exact ⟨0, 1, (-2 : ℤ), 4, by norm_num⟩
  · intro _; exact ⟨0, 0, (-5 : ℤ), (-3 : ℤ), by norm_num⟩
  · intro _; exact ⟨0, 0, 4, (-4 : ℤ), by norm_num⟩
  · intro _; exact ⟨0, 1, 1, (-5 : ℤ), by norm_num⟩
  · intro _; exact ⟨0, 1, 2, 4, by norm_num⟩
  · intro _; exact ⟨0, 0, (-2 : ℤ), 5, by norm_num⟩
  · intro _; exact ⟨0, 0, 0, (-6 : ℤ), by norm_num⟩
  · intro _; exact ⟨0, 1, 4, (-3 : ℤ), by norm_num⟩
  · intro _; exact ⟨0, 0, (-1 : ℤ), (-6 : ℤ), by norm_num⟩
  · intro _; exact ⟨0, 0, 2, 5, by norm_num⟩
  · intro _; exact ⟨0, 0, 1, (-6 : ℤ), by norm_num⟩
  · intro _; exact ⟨0, 0, 5, (-3 : ℤ), by norm_num⟩
  · intro _; exact ⟨0, 0, (-6 : ℤ), 0, by norm_num⟩
  · intro _; exact ⟨0, 0, (-5 : ℤ), 3, by norm_num⟩
  · intro _; exact ⟨0, 1, (-3 : ℤ), 4, by norm_num⟩
  · intro _; exact ⟨0, 1, 5, (-1 : ℤ), by norm_num⟩
  · intro _; exact ⟨0, 0, (-2 : ℤ), (-6 : ℤ), by norm_num⟩
  · intro _; exact ⟨0, 0, (-6 : ℤ), 1, by norm_num⟩
  · intro _; exact ⟨0, 0, 4, 4, by norm_num⟩
  · intro _; exact ⟨0, 0, (-3 : ℤ), 5, by norm_num⟩
  · intro _; exact ⟨0, 0, 2, (-6 : ℤ), by norm_num⟩
  · intro _; exact ⟨0, 1, (-1 : ℤ), 5, by norm_num⟩
  · intro _; exact ⟨0, 1, 5, (-2 : ℤ), by norm_num⟩
  · intro _; exact ⟨0, 0, 5, 3, by norm_num⟩
  · intro _; exact ⟨0, 0, 6, 0, by norm_num⟩
  · intro _; exact ⟨0, 0, 3, 5, by norm_num⟩
  · intro _; exact ⟨0, 1, 4, (-4 : ℤ), by norm_num⟩
  · intro _; exact ⟨0, 0, 4, (-5 : ℤ), by norm_num⟩
  · intro _; exact ⟨0, 0, (-6 : ℤ), 2, by norm_num⟩
  · intro _; exact ⟨0, 0, 6, 1, by norm_num⟩
  · intro _; exact ⟨0, 0, 0, 6, by norm_num⟩
  · intro _; exact ⟨1, 0, (-6 : ℤ), 2, by norm_num⟩
  · intro _; exact ⟨0, 0, (-1 : ℤ), 6, by norm_num⟩
  · intro _; exact ⟨0, 0, (-6 : ℤ), (-3 : ℤ), by norm_num⟩
  · intro _; exact ⟨0, 0, 1, 6, by norm_num⟩
  · intro _; exact ⟨0, 1, 5, (-3 : ℤ), by norm_num⟩
  · intro _; exact ⟨0, 0, 3, (-6 : ℤ), by norm_num⟩
  · intro _; exact ⟨0, 1, (-5 : ℤ), 3, by norm_num⟩
  · intro _; exact ⟨1, 1, (-3 : ℤ), 1, by norm_num⟩
  · intro _; exact ⟨0, 0, (-4 : ℤ), 5, by norm_num⟩
  · intro _; exact ⟨0, 0, (-2 : ℤ), 6, by norm_num⟩
  · intro _; exact ⟨0, 1, (-6 : ℤ), 1, by norm_num⟩
  · intro _; exact ⟨0, 1, 4, 4, by norm_num⟩
  · intro _; exact ⟨0, 0, 0, (-7 : ℤ), by norm_num⟩
  · intro _; exact ⟨0, 0, 2, 6, by norm_num⟩
  · intro _; exact ⟨0, 0, (-1 : ℤ), (-7 : ℤ), by norm_num⟩
  · intro _; exact ⟨0, 0, 5, 4, by norm_num⟩
  · intro _; exact ⟨0, 0, 1, (-7 : ℤ), by norm_num⟩
  · intro _; exact ⟨0, 1, 6, 0, by norm_num⟩
  · intro _; exact ⟨0, 1, 3, 5, by norm_num⟩
  · intro _; exact ⟨0, 0, (-4 : ℤ), (-6 : ℤ), by norm_num⟩
  · intro _; exact ⟨0, 0, (-7 : ℤ), (-1 : ℤ), by norm_num⟩
  · intro _; exact ⟨0, 0, (-6 : ℤ), (-4 : ℤ), by norm_num⟩
  · intro _; exact ⟨0, 0, (-2 : ℤ), (-7 : ℤ), by norm_num⟩
  · intro _; exact ⟨0, 0, (-3 : ℤ), 6, by norm_num⟩
  · intro _; exact ⟨0, 0, 5, (-5 : ℤ), by norm_num⟩
  · intro _; exact ⟨0, 1, (-1 : ℤ), 6, by norm_num⟩
  · intro _; exact ⟨0, 0, 2, (-7 : ℤ), by norm_num⟩
  · intro _; exact ⟨0, 0, 4, (-6 : ℤ), by norm_num⟩
  · intro _; exact ⟨1, 1, (-2 : ℤ), (-4 : ℤ), by norm_num⟩
  · intro _; exact ⟨0, 0, 3, 6, by norm_num⟩
  · intro _; exact ⟨1, 0, 4, (-6 : ℤ), by norm_num⟩
  · intro _; exact ⟨1, 1, 4, (-1 : ℤ), by norm_num⟩
  · intro _; exact ⟨0, 1, (-4 : ℤ), 5, by norm_num⟩
  · intro _; exact ⟨0, 0, 6, (-4 : ℤ), by norm_num⟩
  · intro _; exact ⟨0, 0, (-5 : ℤ), 5, by norm_num⟩
  · intro _; exact ⟨0, 0, (-7 : ℤ), 2, by norm_num⟩
  · intro _; exact ⟨0, 0, (-3 : ℤ), (-7 : ℤ), by norm_num⟩
  · intro _; exact ⟨0, 0, (-6 : ℤ), 4, by norm_num⟩
  · intro _; exact ⟨0, 0, 7, 1, by norm_num⟩
  · intro _; exact ⟨0, 1, 5, 4, by norm_num⟩
  · intro _; exact ⟨0, 0, 0, 7, by norm_num⟩
  · intro _; exact ⟨0, 0, 7, (-2 : ℤ), by norm_num⟩
  · intro _; exact ⟨0, 0, (-1 : ℤ), 7, by norm_num⟩
  · intro _; exact ⟨0, 0, (-4 : ℤ), 6, by norm_num⟩
  · intro _; exact ⟨0, 0, 1, 7, by norm_num⟩
  · intro _; exact ⟨0, 0, (-5 : ℤ), (-6 : ℤ), by norm_num⟩
  · intro _; exact ⟨0, 0, (-6 : ℤ), (-5 : ℤ), by norm_num⟩
  · intro _; exact ⟨0, 1, (-3 : ℤ), 6, by norm_num⟩
  · intro _; exact ⟨0, 1, 5, (-5 : ℤ), by norm_num⟩
  · intro _; exact ⟨0, 0, 6, 4, by norm_num⟩
  · intro _; exact ⟨0, 0, (-2 : ℤ), 7, by norm_num⟩
  · intro _; exact ⟨0, 0, 4, 6, by norm_num⟩
  · intro _; exact ⟨0, 0, (-7 : ℤ), 3, by norm_num⟩
  · intro _; exact ⟨0, 1, 3, 6, by norm_num⟩
  · intro _; exact ⟨0, 0, 2, 7, by norm_num⟩
  · intro _; exact ⟨0, 0, 0, (-8 : ℤ), by norm_num⟩
  · intro _; exact ⟨0, 0, (-4 : ℤ), (-7 : ℤ), by norm_num⟩
  · intro _; exact ⟨0, 0, (-1 : ℤ), (-8 : ℤ), by norm_num⟩
  · intro _; exact ⟨0, 0, 6, (-5 : ℤ), by norm_num⟩
  · intro _; exact ⟨0, 0, 1, (-8 : ℤ), by norm_num⟩
  · intro _; exact ⟨0, 1, (-3 : ℤ), (-7 : ℤ), by norm_num⟩
  · intro _; exact ⟨0, 1, (-6 : ℤ), 4, by norm_num⟩
  · intro _; exact ⟨0, 1, 7, 1, by norm_num⟩
  · intro _; exact ⟨0, 0, (-8 : ℤ), 0, by norm_num⟩
  · intro _; exact ⟨0, 0, (-3 : ℤ), 7, by norm_num⟩
  · intro _; exact ⟨0, 0, (-2 : ℤ), (-8 : ℤ), by norm_num⟩
  · intro _; exact ⟨0, 0, (-6 : ℤ), 5, by norm_num⟩
  · intro _; exact ⟨0, 1, (-4 : ℤ), 6, by norm_num⟩
  · intro _; exact ⟨0, 0, (-8 : ℤ), 1, by norm_num⟩
  · intro _; exact ⟨0, 0, 2, (-8 : ℤ), by norm_num⟩
  · intro _; exact ⟨0, 0, 3, 7, by norm_num⟩
  · intro _; exact ⟨0, 0, (-8 : ℤ), (-2 : ℤ), by norm_num⟩
  · intro _; exact ⟨1, 0, 2, (-8 : ℤ), by norm_num⟩
  · intro _; exact ⟨0, 0, 7, (-4 : ℤ), by norm_num⟩
  · intro _; exact ⟨0, 1, (-2 : ℤ), 7, by norm_num⟩
  · intro _; exact ⟨0, 0, (-7 : ℤ), 4, by norm_num⟩
  · intro _; exact ⟨0, 1, (-7 : ℤ), 3, by norm_num⟩
  · intro _; exact ⟨0, 0, (-6 : ℤ), (-6 : ℤ), by norm_num⟩
  · intro _; exact ⟨0, 0, 6, 5, by norm_num⟩
  · intro _; exact ⟨0, 0, (-3 : ℤ), (-8 : ℤ), by norm_num⟩
  · intro _; exact ⟨0, 0, 8, (-1 : ℤ), by norm_num⟩
  · intro _; exact ⟨0, 1, (-1 : ℤ), (-8 : ℤ), by norm_num⟩
  · intro _; exact ⟨0, 0, (-5 : ℤ), (-7 : ℤ), by norm_num⟩
  · intro _; exact ⟨0, 1, 1, (-8 : ℤ), by norm_num⟩
  · intro _; exact ⟨0, 0, (-4 : ℤ), 7, by norm_num⟩
  · intro _; exact ⟨0, 0, 3, (-8 : ℤ), by norm_num⟩
  · intro _; exact ⟨1, 1, 4, 4, by norm_num⟩
  · intro _; exact ⟨0, 0, 0, 8, by norm_num⟩
  · intro _; exact ⟨0, 1, (-3 : ℤ), 7, by norm_num⟩
  · intro _; exact ⟨0, 0, (-1 : ℤ), 8, by norm_num⟩
  · intro _; exact ⟨0, 1, (-6 : ℤ), 5, by norm_num⟩
  · intro _; exact ⟨0, 0, 1, 8, by norm_num⟩
  · intro _; exact ⟨0, 0, 4, 7, by norm_num⟩
  · intro _; exact ⟨0, 1, 2, (-8 : ℤ), by norm_num⟩
  · intro _; exact ⟨0, 1, 3, 7, by norm_num⟩
  · intro _; exact ⟨0, 0, 8, 2, by norm_num⟩
  · intro _; exact ⟨0, 0, (-8 : ℤ), 3, by norm_num⟩
  · intro _; exact ⟨0, 0, (-2 : ℤ), 8, by norm_num⟩
  · intro _; exact ⟨0, 0, 7, (-5 : ℤ), by norm_num⟩
  · intro _; exact ⟨0, 0, (-4 : ℤ), (-8 : ℤ), by norm_num⟩
  · intro _; exact ⟨0, 0, 8, (-3 : ℤ), by norm_num⟩
  · intro _; exact ⟨0, 0, 2, 8, by norm_num⟩
  · intro _; exact ⟨0, 1, 6, 5, by norm_num⟩
  · intro _; exact ⟨0, 0, (-8 : ℤ), (-4 : ℤ), by norm_num⟩
  · intro _; exact ⟨0, 0, 0, (-9 : ℤ), by norm_num⟩
  · intro _; exact ⟨3, 0, (-1 : ℤ), 7, by norm_num⟩
  · intro _; exact ⟨0, 0, (-1 : ℤ), (-9 : ℤ), by norm_num⟩
  · intro _; exact ⟨0, 0, 4, (-8 : ℤ), by norm_num⟩
  · intro _; exact ⟨0, 0, 1, (-9 : ℤ), by norm_num⟩
  · intro _; exact ⟨0, 1, 3, (-8 : ℤ), by norm_num⟩
  · intro _; exact ⟨0, 0, (-5 : ℤ), 7, by norm_num⟩
  · intro _; exact ⟨0, 0, (-3 : ℤ), 8, by norm_num⟩
  · intro _; exact ⟨0, 0, 8, 3, by norm_num⟩
  · intro _; exact ⟨0, 0, 6, 6, by norm_num⟩
  · intro _; exact ⟨0, 0, (-2 : ℤ), (-9 : ℤ), by norm_num⟩
  · intro _; exact ⟨0, 0, (-7 : ℤ), (-6 : ℤ), by norm_num⟩
  · intro _; exact ⟨0, 1, 4, 7, by norm_num⟩
  · intro _; exact ⟨0, 0, 3, 8, by norm_num⟩
  · intro _; exact ⟨0, 0, 2, (-9 : ℤ), by norm_num⟩
  · intro _; exact ⟨0, 0, (-8 : ℤ), 4, by norm_num⟩
  · intro _; exact ⟨0, 0, 5, 7, by norm_num⟩
  · intro _; exact ⟨0, 0, (-9 : ℤ), (-2 : ℤ), by norm_num⟩
  · intro _; exact ⟨0, 1, 7, (-5 : ℤ), by norm_num⟩
  · intro _; exact ⟨0, 1, (-4 : ℤ), (-8 : ℤ), by norm_num⟩
  · intro _; exact ⟨0, 1, 8, (-3 : ℤ), by norm_num⟩
  · intro _; exact ⟨0, 0, (-5 : ℤ), (-8 : ℤ), by norm_num⟩
  · intro _; exact ⟨0, 0, 6, (-7 : ℤ), by norm_num⟩
  · intro _; exact ⟨0, 1, (-8 : ℤ), (-4 : ℤ), by norm_num⟩
  · intro _; exact ⟨0, 0, (-3 : ℤ), (-9 : ℤ), by norm_num⟩
  · intro _; exact ⟨0, 0, 7, (-6 : ℤ), by norm_num⟩
  · intro _; exact ⟨0, 1, (-1 : ℤ), (-9 : ℤ), by norm_num⟩
  · intro _; exact ⟨0, 0, (-4 : ℤ), 8, by norm_num⟩
  · intro _; exact ⟨0, 0, 9, (-1 : ℤ), by norm_num⟩
  · intro _; exact ⟨1, 1, (-5 : ℤ), 5, by norm_num⟩
  · intro _; exact ⟨0, 0, 3, (-9 : ℤ), by norm_num⟩
  · intro _; exact ⟨0, 0, 5, (-8 : ℤ), by norm_num⟩
  · intro _; exact ⟨0, 0, 9, 1, by norm_num⟩
  · intro _; exact ⟨0, 1, 6, 6, by norm_num⟩
  · intro _; exact ⟨0, 1, (-2 : ℤ), (-9 : ℤ), by norm_num⟩
  · intro _; exact ⟨0, 0, 4, 8, by norm_num⟩
  · intro _; exact ⟨0, 0, 0, 9, by norm_num⟩
  · intro _; exact ⟨0, 1, 3, 8, by norm_num⟩
  · intro _; exact ⟨0, 0, (-1 : ℤ), 9, by norm_num⟩
  · intro _; exact ⟨0, 1, (-8 : ℤ), 4, by norm_num⟩
  · intro _; exact ⟨0, 0, 1, 9, by norm_num⟩
  · intro _; exact ⟨0, 1, (-9 : ℤ), (-2 : ℤ), by norm_num⟩
  · intro _; exact ⟨0, 0, (-9 : ℤ), 3, by norm_num⟩
  · intro _; exact ⟨0, 0, 9, 2, by norm_num⟩
  · intro _; exact ⟨0, 0, (-4 : ℤ), (-9 : ℤ), by norm_num⟩
  · intro _; exact ⟨0, 1, (-5 : ℤ), (-8 : ℤ), by norm_num⟩
  · intro _; exact ⟨0, 0, (-2 : ℤ), 9, by norm_num⟩
  · intro _; exact ⟨1, 0, (-4 : ℤ), (-9 : ℤ), by norm_num⟩
  · intro _; exact ⟨0, 0, (-7 : ℤ), (-7 : ℤ), by norm_num⟩
  · intro _; exact ⟨0, 0, 7, 6, by norm_num⟩
  · intro _; exact ⟨0, 0, 2, 9, by norm_num⟩
  · intro _; exact ⟨0, 1, (-4 : ℤ), 8, by norm_num⟩
  · intro _; exact ⟨0, 0, 4, (-9 : ℤ), by norm_num⟩
  · intro _; exact ⟨0, 0, (-5 : ℤ), 8, by norm_num⟩
  · intro _; exact ⟨0, 1, 3, (-9 : ℤ), by norm_num⟩
  · intro _; exact ⟨0, 0, 0, (-10 : ℤ), by norm_num⟩
  · intro _; exact ⟨0, 1, 9, 1, by norm_num⟩
  · intro _; exact ⟨0, 0, (-1 : ℤ), (-10 : ℤ), by norm_num⟩
  · intro _; exact ⟨1, 0, 0, (-10 : ℤ), by norm_num⟩
  · intro _; exact ⟨0, 0, 1, (-10 : ℤ), by norm_num⟩
  · intro _; exact ⟨0, 0, (-3 : ℤ), 9, by norm_num⟩
  · intro _; exact ⟨1, 1, (-6 : ℤ), 5, by norm_num⟩
  · intro _; exact ⟨0, 0, 7, (-7 : ℤ), by norm_num⟩
  · intro _; exact ⟨0, 0, 5, 8, by norm_num⟩
  · intro _; exact ⟨0, 1, 1, 9, by norm_num⟩
  · intro _; exact ⟨0, 0, (-2 : ℤ), (-10 : ℤ), by norm_num⟩
  · intro _; exact ⟨0, 0, 3, 9, by norm_num⟩
  · intro _; exact ⟨0, 0, 9, (-4 : ℤ), by norm_num⟩
  · intro _; exact ⟨0, 1, (-4 : ℤ), (-9 : ℤ), by norm_num⟩
  · intro _; exact ⟨0, 0, 2, (-10 : ℤ), by norm_num⟩
  · intro _; exact ⟨0, 0, (-5 : ℤ), (-9 : ℤ), by norm_num⟩
  · intro _; exact ⟨0, 0, 8, (-6 : ℤ), by norm_num⟩
  · intro _; exact ⟨0, 1, (-7 : ℤ), (-7 : ℤ), by norm_num⟩
  · intro _; exact ⟨0, 0, (-10 : ℤ), (-2 : ℤ), by norm_num⟩
  · intro _; exact ⟨0, 0, (-9 : ℤ), (-5 : ℤ), by norm_num⟩
