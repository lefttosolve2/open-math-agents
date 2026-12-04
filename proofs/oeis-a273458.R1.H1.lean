import OMAReductions.R_oeis_a273458_R1

-- Credit: @dogaozden

open OMA.S_oeis_a273458 in
theorem OMA.R_oeis_a273458_R1.H1_holds : OMA.R_oeis_a273458_R1.H1 := by
  intro n hn
  interval_cases n
  · exact ⟨0, 0, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨0, 0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨1, 0, 0, (-1 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨1, 0, 1, (-1 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨1, 1, 1, (-1 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨2, 0, 0, (-1 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨1, 0, 1, (-2 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨1, 1, (-1 : ℤ), 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨2, 0, 0, (-2 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨2, 0, 1, (-2 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨2, 1, 1, (-2 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨3, 0, (-1 : ℤ), (-1 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨3, 1, (-1 : ℤ), (-1 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨2, 1, 2, (-2 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨2, 0, 1, (-3 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨3, 1, 1, (-2 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨2, 2, 2, (-2 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨2, 0, 2, (-3 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨2, 1, 2, (-3 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨3, 0, 1, (-3 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨3, 1, 1, (-3 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨2, 2, (-2 : ℤ), 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨3, 0, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨3, 1, 2, (-3 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨2, 0, 2, 4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨4, 0, 0, (-3 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨3, 0, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨4, 1, 1, (-3 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨3, 1, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨3, 0, 2, (-4 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨2, 0, 1, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨3, 2, 3, (-3 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨4, 0, 0, 4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨4, 0, 1, (-4 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨2, 1, 2, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨3, 1, 3, (-4 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨3, 1, 1, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨4, 1, 2, (-4 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨1, 0, 1, 6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨5, 2, 1, (-3 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨2, 0, 0, 6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨5, 0, 0, (-4 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨2, 1, 1, 6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨3, 0, 3, (-5 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨3, 1, 3, (-5 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨4, 0, 2, (-5 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨3, 0, (-1 : ℤ), 6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨5, 3, 2, (-3 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨2, 2, 2, 6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨5, 2, 2, (-4 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨1, 0, 0, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨4, 1, 3, (-5 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨1, 1, 1, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨6, 0, (-1 : ℤ), (-4 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨2, 0, (-1 : ℤ), 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨5, 1, 2, (-5 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨4, 0, 2, (-6 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨4, 3, 4, (-4 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨2, 2, 1, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨5, 3, 3, (-4 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨3, 1, (-1 : ℤ), 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨4, 0, 3, (-6 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨3, 0, (-2 : ℤ), 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨5, 2, 3, (-5 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨0, 0, 0, 8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨5, 0, 2, (-6 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨1, 0, (-1 : ℤ), 8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨7, 0, (-3 : ℤ), (-3 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨3, 3, 1, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨4, 1, 4, (-6 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨2, 1, (-1 : ℤ), 8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨5, 1, 3, (-6 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨2, 0, (-2 : ℤ), 8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨4, 4, (-4 : ℤ), 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨4, 0, 3, (-7 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨5, 3, 4, (-5 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨7, 1, (-1 : ℤ), (-5 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨6, 1, 2, (-6 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨3, 1, (-2 : ℤ), 8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨6, 3, 3, (-5 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨6, 2, 2, (-6 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨4, 0, 4, (-7 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨3, 0, (-3 : ℤ), 8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨5, 0, 3, (-7 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨1, 1, (-1 : ℤ), 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨6, 2, 3, (-6 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨5, 3, 4, (-6 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨7, 1, 1, (-6 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨4, 2, (-2 : ℤ), 8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨6, 0, 2, (-7 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨2, 1, (-2 : ℤ), 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨5, 1, 4, (-7 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨7, 5, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨6, 4, 4, (-5 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨5, 2, 4, (-7 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨5, 3, 5, (-6 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨4, 0, 4, (-8 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨6, 3, 4, (-6 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨3, 2, (-2 : ℤ), 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨7, 0, 1, (-7 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨3, 1, (-3 : ℤ), 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨8, 0, (-1 : ℤ), (-6 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨5, 2, (-3 : ℤ), 8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨5, 2, 5, (-7 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨6, 0, 2, (-8 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨5, 0, 4, (-8 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨5, 1, 4, (-8 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨9, 1, (-3 : ℤ), (-4 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨5, 3, 5, (-7 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨6, 0, 3, (-8 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨4, 2, (-3 : ℤ), 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨5, 5, (-5 : ℤ), 6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨2, 2, (-2 : ℤ), 10, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨6, 4, 5, (-6 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨4, 1, (-4 : ℤ), 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨5, 1, 5, (-8 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨7, 3, 3, (-7 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨6, 1, 4, (-8 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨5, 2, 5, (-8 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨6, 3, 5, (-7 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨6, 2, 4, (-8 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨8, 2, 2, (-7 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨3, 2, (-3 : ℤ), 10, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨7, 1, 3, (-8 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨5, 3, (-3 : ℤ), 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨8, 4, 3, (-6 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨5, 2, (-4 : ℤ), 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨9, 3, 1, (-6 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨8, 0, 0, (-8 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨6, 2, 5, (-8 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨7, 4, 4, (-7 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨5, 0, 5, (-9 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨5, 1, 5, (-9 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨6, 0, 4, (-9 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨4, 3, (-3 : ℤ), 10, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨7, 5, 5, (-6 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨4, 2, (-4 : ℤ), 10, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨6, 4, 6, (-7 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨7, 3, 4, (-8 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨7, 0, 3, (-9 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨7, 1, 3, (-9 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨8, 2, 3, (-8 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨6, 3, (-4 : ℤ), 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨6, 1, 5, (-9 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨6, 6, 6, (-6 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨6, 3, 6, (-8 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨6, 2, 5, (-9 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨7, 1, 4, (-9 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨3, 3, (-3 : ℤ), 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨8, 0, 2, (-9 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨5, 0, 5, (-10 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨9, 5, 3, (-6 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨6, 0, 4, (-10 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨8, 3, 4, (-8 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨5, 2, (-5 : ℤ), 10, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨8, 1, 3, (-9 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨9, 7, 1, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨6, 2, 6, (-9 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨7, 0, 3, (-10 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨7, 2, 5, (-9 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨8, 4, 4, (-8 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨6, 0, 5, (-10 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨4, 3, (-4 : ℤ), 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨8, 5, 5, (-7 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨7, 3, 5, (-9 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨7, 0, 4, (-10 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨7, 1, 4, (-10 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨9, 1, 2, (-9 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨6, 4, (-4 : ℤ), 10, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨8, 4, 5, (-8 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨6, 3, (-5 : ℤ), 10, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨9, 5, 4, (-7 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨11, 1, (-5 : ℤ), (-5 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨6, 1, 6, (-10 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨7, 5, 6, (-8 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨7, 1, 5, (-10 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨6, 2, 6, (-10 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨9, 4, 4, (-8 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨5, 4, (-4 : ℤ), 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨8, 3, 5, (-9 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨5, 3, (-5 : ℤ), 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨8, 1, 4, (-10 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨6, 0, 5, (-11 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨7, 6, 7, (-7 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨8, 2, 4, (-10 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨8, 6, 6, (-7 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨7, 0, 4, (-11 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨7, 5, 7, (-8 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨13, 3, 1, (-3 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨7, 2, 6, (-10 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨7, 4, (-5 : ℤ), 10, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨9, 1, 3, (-10 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨4, 4, (-4 : ℤ), 12, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨6, 0, 6, (-11 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨6, 1, 6, (-11 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨7, 0, 5, (-11 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨7, 1, 5, (-11 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨8, 4, 6, (-9 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨6, 4, (-5 : ℤ), 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨10, 3, 3, (-9 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨8, 6, 6, (-8 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨8, 0, 4, (-11 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨6, 3, (-6 : ℤ), 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨9, 4, 5, (-9 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨7, 5, 7, (-9 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨10, 1, 2, (-10 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨8, 5, 6, (-9 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨7, 1, 6, (-11 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨10, 2, 2, (-10 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨8, 3, 6, (-10 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨5, 4, (-5 : ℤ), 12, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨7, 7, (-7 : ℤ), 8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨9, 1, 3, (-11 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨8, 6, 7, (-8 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨7, 4, 7, (-10 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨9, 3, 5, (-10 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨6, 0, 6, (-12 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨9, 6, 6, (-8 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨7, 0, 5, (-12 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨8, 5, 7, (-9 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨7, 5, (-5 : ℤ), 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨11, 0, 0, (-10 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨7, 4, (-6 : ℤ), 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨7, 2, 7, (-11 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨8, 0, 4, (-12 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨8, 2, 6, (-11 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨8, 7, 7, (-8 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨11, 4, 3, (-9 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨7, 3, 7, (-11 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨7, 0, 6, (-12 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨6, 5, (-5 : ℤ), 12, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨9, 2, 5, (-11 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨6, 4, (-6 : ℤ), 12, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨8, 0, 5, (-12 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨8, 1, 5, (-12 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨11, 7, 4, (-7 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨9, 3, 5, (-11 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨11, 6, 4, (-8 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨8, 5, 7, (-10 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨11, 3, 3, (-10 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨10, 10, 2, 6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨8, 7, 8, (-8 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨9, 1, 4, (-12 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨7, 1, 7, (-12 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨5, 5, (-5 : ℤ), 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨8, 1, 6, (-12 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨7, 2, 7, (-12 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨9, 3, 6, (-11 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨8, 2, 6, (-12 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨8, 0, 8, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 3, by norm_num⟩
  · exact ⟨8, 4, 7, (-11 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨9, 0, 7, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 3, by norm_num⟩
  · exact ⟨11, 1, 7, (-9 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨8, 5, 8, (-10 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨7, 0, 6, (-13 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨9, 5, 7, (-10 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨8, 8, 8, (-8 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨8, 0, 7, 12, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 3, by norm_num⟩
  · exact ⟨7, 4, (-7 : ℤ), 12, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨11, 7, 5, (-8 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨9, 7, 7, (-9 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨8, 2, 7, (-12 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨9, 0, 9, (-10 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨9, 1, 9, 10, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 3, by norm_num⟩
  · exact ⟨8, 6, 8, (-10 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨8, 4, 8, (-11 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨6, 5, (-6 : ℤ), 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨7, 0, 7, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 3, by norm_num⟩
  · exact ⟨7, 1, 7, (-13 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨8, 0, 6, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 3, by norm_num⟩
  · exact ⟨8, 1, 6, (-13 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨10, 1, 7, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 3, by norm_num⟩
  · exact ⟨10, 6, 6, (-10 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨8, 1, 8, 12, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 3, by norm_num⟩
  · exact ⟨8, 5, 8, (-11 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨9, 0, 5, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 3, by norm_num⟩
  · exact ⟨9, 1, 5, (-13 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨10, 8, 7, (-8 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨10, 0, 3, (-13 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨10, 7, 7, (-9 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨8, 6, (-6 : ℤ), 12, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨7, 0, 6, 14, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 3, by norm_num⟩
  · exact ⟨8, 5, (-7 : ℤ), 12, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨8, 1, 7, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 3, by norm_num⟩
  · exact ⟨15, 5, 3, (-5 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨8, 0, 5, 14, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 3, by norm_num⟩
  · exact ⟨8, 2, 7, (-13 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨9, 1, 6, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 3, by norm_num⟩
  · exact ⟨8, 4, 8, (-12 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨10, 2, 8, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 3, by norm_num⟩
  · exact ⟨7, 6, (-6 : ℤ), 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨9, 5, 8, (-11 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨7, 5, (-7 : ℤ), 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨9, 0, 4, 14, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 3, by norm_num⟩
  · exact ⟨7, 0, 7, (-14 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨7, 1, 7, 14, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 3, by norm_num⟩
  · exact ⟨8, 0, 6, (-14 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨6, 0, 6, 15, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 3, by norm_num⟩
  · exact ⟨10, 2, 5, (-13 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨7, 0, 5, 15, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 3, by norm_num⟩
  · exact ⟨11, 1, 3, (-13 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
