import OMAReductions.R_oeis_a270073_R1

-- Credit: @dogaozden

open OMA.S_oeis_a270073 in
theorem OMA.R_oeis_a270073_R1.H1_holds : OMA.R_oeis_a270073_R1.H1 := by
  intro n hn
  interval_cases n
  · exact ⟨0, 0, 0, 0, by norm_num, by norm_num, by norm_num, ⟨0, by norm_num⟩⟩
  · exact ⟨0, 0, 1, 0, by norm_num, by norm_num, by norm_num, ⟨0, by norm_num⟩⟩
  · exact ⟨0, 1, 1, 0, by norm_num, by norm_num, by norm_num, ⟨0, by norm_num⟩⟩
  · exact ⟨1, 1, 1, 0, by norm_num, by norm_num, by norm_num, ⟨1, by norm_num⟩⟩
  · exact ⟨0, 0, 2, 0, by norm_num, by norm_num, by norm_num, ⟨0, by norm_num⟩⟩
  · exact ⟨0, 0, 2, 1, by norm_num, by norm_num, by norm_num, ⟨2, by norm_num⟩⟩
  · exact ⟨0, 1, 2, 1, by norm_num, by norm_num, by norm_num, ⟨2, by norm_num⟩⟩
  · exact ⟨1, 2, 1, 1, by norm_num, by norm_num, by norm_num, ⟨2, by norm_num⟩⟩
  · exact ⟨0, 2, 2, 0, by norm_num, by norm_num, by norm_num, ⟨0, by norm_num⟩⟩
  · exact ⟨0, 0, 3, 0, by norm_num, by norm_num, by norm_num, ⟨0, by norm_num⟩⟩
  · exact ⟨0, 1, 3, 0, by norm_num, by norm_num, by norm_num, ⟨0, by norm_num⟩⟩
  · exact ⟨1, 1, 3, 0, by norm_num, by norm_num, by norm_num, ⟨1, by norm_num⟩⟩
  · exact ⟨1, 3, 1, (-1 : ℤ), by norm_num, by norm_num, by norm_num, ⟨1, by norm_num⟩⟩
  · exact ⟨0, 2, 3, 0, by norm_num, by norm_num, by norm_num, ⟨0, by norm_num⟩⟩
  · exact ⟨0, 3, 2, 1, by norm_num, by norm_num, by norm_num, ⟨2, by norm_num⟩⟩
  · exact ⟨2, 3, 1, (-1 : ℤ), by norm_num, by norm_num, by norm_num, ⟨2, by norm_num⟩⟩
  · exact ⟨0, 0, 4, 0, by norm_num, by norm_num, by norm_num, ⟨0, by norm_num⟩⟩
  · exact ⟨0, 1, 4, 0, by norm_num, by norm_num, by norm_num, ⟨0, by norm_num⟩⟩
  · exact ⟨0, 3, 3, 0, by norm_num, by norm_num, by norm_num, ⟨0, by norm_num⟩⟩
  · exact ⟨1, 1, 4, 1, by norm_num, by norm_num, by norm_num, ⟨3, by norm_num⟩⟩
  · exact ⟨0, 0, 4, 2, by norm_num, by norm_num, by norm_num, ⟨4, by norm_num⟩⟩
  · exact ⟨0, 1, 4, 2, by norm_num, by norm_num, by norm_num, ⟨4, by norm_num⟩⟩
  · exact ⟨1, 4, 2, (-1 : ℤ), by norm_num, by norm_num, by norm_num, ⟨0, by norm_num⟩⟩
  · exact ⟨2, 3, 3, (-1 : ℤ), by norm_num, by norm_num, by norm_num, ⟨0, by norm_num⟩⟩
  · exact ⟨0, 2, 4, 2, by norm_num, by norm_num, by norm_num, ⟨4, by norm_num⟩⟩
  · exact ⟨0, 0, 5, 0, by norm_num, by norm_num, by norm_num, ⟨0, by norm_num⟩⟩
  · exact ⟨0, 1, 5, 0, by norm_num, by norm_num, by norm_num, ⟨0, by norm_num⟩⟩
  · exact ⟨1, 1, 4, 3, by norm_num, by norm_num, by norm_num, ⟨5, by norm_num⟩⟩
  · exact ⟨2, 4, 2, 2, by norm_num, by norm_num, by norm_num, ⟨4, by norm_num⟩⟩
  · exact ⟨0, 2, 5, 0, by norm_num, by norm_num, by norm_num, ⟨0, by norm_num⟩⟩
  · exact ⟨0, 5, 2, 1, by norm_num, by norm_num, by norm_num, ⟨2, by norm_num⟩⟩
  · exact ⟨1, 5, 2, 1, by norm_num, by norm_num, by norm_num, ⟨3, by norm_num⟩⟩
  · exact ⟨0, 4, 4, 0, by norm_num, by norm_num, by norm_num, ⟨0, by norm_num⟩⟩
  · exact ⟨1, 4, 4, 0, by norm_num, by norm_num, by norm_num, ⟨2, by norm_num⟩⟩
  · exact ⟨0, 3, 5, 0, by norm_num, by norm_num, by norm_num, ⟨0, by norm_num⟩⟩
  · exact ⟨3, 3, 4, (-1 : ℤ), by norm_num, by norm_num, by norm_num, ⟨1, by norm_num⟩⟩
  · exact ⟨0, 0, 6, 0, by norm_num, by norm_num, by norm_num, ⟨0, by norm_num⟩⟩
  · exact ⟨0, 1, 6, 0, by norm_num, by norm_num, by norm_num, ⟨0, by norm_num⟩⟩
  · exact ⟨1, 1, 6, 0, by norm_num, by norm_num, by norm_num, ⟨1, by norm_num⟩⟩
  · exact ⟨1, 6, 1, (-1 : ℤ), by norm_num, by norm_num, by norm_num, ⟨2, by norm_num⟩⟩
  · exact ⟨0, 2, 6, 0, by norm_num, by norm_num, by norm_num, ⟨0, by norm_num⟩⟩
  · exact ⟨0, 4, 5, 0, by norm_num, by norm_num, by norm_num, ⟨0, by norm_num⟩⟩
  · exact ⟨1, 1, 6, 2, by norm_num, by norm_num, by norm_num, ⟨5, by norm_num⟩⟩
  · exact ⟨3, 3, 5, 0, by norm_num, by norm_num, by norm_num, ⟨3, by norm_num⟩⟩
  · exact ⟨2, 2, 6, 0, by norm_num, by norm_num, by norm_num, ⟨2, by norm_num⟩⟩
  · exact ⟨0, 0, 6, 3, by norm_num, by norm_num, by norm_num, ⟨6, by norm_num⟩⟩
  · exact ⟨0, 1, 6, 3, by norm_num, by norm_num, by norm_num, ⟨6, by norm_num⟩⟩
  · exact ⟨1, 6, 3, (-1 : ℤ), by norm_num, by norm_num, by norm_num, ⟨0, by norm_num⟩⟩
  · exact ⟨2, 6, 2, (-2 : ℤ), by norm_num, by norm_num, by norm_num, ⟨2, by norm_num⟩⟩
  · exact ⟨0, 0, 7, 0, by norm_num, by norm_num, by norm_num, ⟨0, by norm_num⟩⟩
  · exact ⟨0, 1, 7, 0, by norm_num, by norm_num, by norm_num, ⟨0, by norm_num⟩⟩
  · exact ⟨1, 1, 7, 0, by norm_num, by norm_num, by norm_num, ⟨1, by norm_num⟩⟩
  · exact ⟨0, 4, 6, 0, by norm_num, by norm_num, by norm_num, ⟨0, by norm_num⟩⟩
  · exact ⟨0, 2, 7, 0, by norm_num, by norm_num, by norm_num, ⟨0, by norm_num⟩⟩
  · exact ⟨0, 3, 6, 3, by norm_num, by norm_num, by norm_num, ⟨6, by norm_num⟩⟩
  · exact ⟨1, 2, 7, 1, by norm_num, by norm_num, by norm_num, ⟨4, by norm_num⟩⟩
  · exact ⟨0, 6, 4, 2, by norm_num, by norm_num, by norm_num, ⟨4, by norm_num⟩⟩
  · exact ⟨2, 2, 7, 0, by norm_num, by norm_num, by norm_num, ⟨2, by norm_num⟩⟩
  · exact ⟨0, 3, 7, 0, by norm_num, by norm_num, by norm_num, ⟨0, by norm_num⟩⟩
  · exact ⟨3, 3, 5, 4, by norm_num, by norm_num, by norm_num, ⟨7, by norm_num⟩⟩
  · exact ⟨1, 7, 3, (-1 : ℤ), by norm_num, by norm_num, by norm_num, ⟨1, by norm_num⟩⟩
  · exact ⟨0, 4, 6, 3, by norm_num, by norm_num, by norm_num, ⟨6, by norm_num⟩⟩
  · exact ⟨3, 4, 6, (-1 : ℤ), by norm_num, by norm_num, by norm_num, ⟨0, by norm_num⟩⟩
  · exact ⟨1, 6, 5, 1, by norm_num, by norm_num, by norm_num, ⟨4, by norm_num⟩⟩
  · exact ⟨0, 0, 8, 0, by norm_num, by norm_num, by norm_num, ⟨0, by norm_num⟩⟩
  · exact ⟨0, 0, 8, 1, by norm_num, by norm_num, by norm_num, ⟨4, by norm_num⟩⟩
  · exact ⟨0, 1, 8, 1, by norm_num, by norm_num, by norm_num, ⟨4, by norm_num⟩⟩
  · exact ⟨3, 3, 7, 0, by norm_num, by norm_num, by norm_num, ⟨3, by norm_num⟩⟩
  · exact ⟨0, 2, 8, 0, by norm_num, by norm_num, by norm_num, ⟨0, by norm_num⟩⟩
  · exact ⟨0, 2, 8, 1, by norm_num, by norm_num, by norm_num, ⟨4, by norm_num⟩⟩
  · exact ⟨0, 5, 6, 3, by norm_num, by norm_num, by norm_num, ⟨6, by norm_num⟩⟩
  · exact ⟨1, 6, 5, 3, by norm_num, by norm_num, by norm_num, ⟨6, by norm_num⟩⟩
  · exact ⟨0, 6, 6, 0, by norm_num, by norm_num, by norm_num, ⟨0, by norm_num⟩⟩
  · exact ⟨0, 3, 8, 0, by norm_num, by norm_num, by norm_num, ⟨0, by norm_num⟩⟩
  · exact ⟨0, 3, 8, 1, by norm_num, by norm_num, by norm_num, ⟨4, by norm_num⟩⟩
  · exact ⟨1, 1, 8, 3, by norm_num, by norm_num, by norm_num, ⟨7, by norm_num⟩⟩
  · exact ⟨2, 2, 8, 2, by norm_num, by norm_num, by norm_num, ⟨6, by norm_num⟩⟩
  · exact ⟨2, 6, 6, (-1 : ℤ), by norm_num, by norm_num, by norm_num, ⟨0, by norm_num⟩⟩
  · exact ⟨1, 4, 6, 5, by norm_num, by norm_num, by norm_num, ⟨8, by norm_num⟩⟩
  · exact ⟨2, 7, 5, (-1 : ℤ), by norm_num, by norm_num, by norm_num, ⟨2, by norm_num⟩⟩
  · exact ⟨0, 0, 8, 4, by norm_num, by norm_num, by norm_num, ⟨8, by norm_num⟩⟩
  · exact ⟨0, 0, 9, 0, by norm_num, by norm_num, by norm_num, ⟨0, by norm_num⟩⟩
  · exact ⟨0, 1, 9, 0, by norm_num, by norm_num, by norm_num, ⟨0, by norm_num⟩⟩
  · exact ⟨1, 1, 9, 0, by norm_num, by norm_num, by norm_num, ⟨1, by norm_num⟩⟩
  · exact ⟨0, 2, 8, 4, by norm_num, by norm_num, by norm_num, ⟨8, by norm_num⟩⟩
  · exact ⟨0, 0, 9, 2, by norm_num, by norm_num, by norm_num, ⟨6, by norm_num⟩⟩
  · exact ⟨0, 1, 9, 2, by norm_num, by norm_num, by norm_num, ⟨6, by norm_num⟩⟩
  · exact ⟨2, 9, 1, (-1 : ℤ), by norm_num, by norm_num, by norm_num, ⟨4, by norm_num⟩⟩
  · exact ⟨2, 8, 4, (-2 : ℤ), by norm_num, by norm_num, by norm_num, ⟨0, by norm_num⟩⟩
  · exact ⟨0, 2, 9, 2, by norm_num, by norm_num, by norm_num, ⟨6, by norm_num⟩⟩
  · exact ⟨0, 3, 9, 0, by norm_num, by norm_num, by norm_num, ⟨0, by norm_num⟩⟩
  · exact ⟨1, 1, 8, 5, by norm_num, by norm_num, by norm_num, ⟨9, by norm_num⟩⟩
  · exact ⟨3, 9, 1, (-1 : ℤ), by norm_num, by norm_num, by norm_num, ⟨5, by norm_num⟩⟩
  · exact ⟨2, 8, 5, 0, by norm_num, by norm_num, by norm_num, ⟨4, by norm_num⟩⟩
  · exact ⟨0, 3, 9, 2, by norm_num, by norm_num, by norm_num, ⟨6, by norm_num⟩⟩
  · exact ⟨3, 6, 7, (-1 : ℤ), by norm_num, by norm_num, by norm_num, ⟨2, by norm_num⟩⟩
  · exact ⟨0, 4, 8, 4, by norm_num, by norm_num, by norm_num, ⟨8, by norm_num⟩⟩
  · exact ⟨0, 4, 9, 0, by norm_num, by norm_num, by norm_num, ⟨0, by norm_num⟩⟩
  · exact ⟨0, 7, 7, 0, by norm_num, by norm_num, by norm_num, ⟨0, by norm_num⟩⟩
  · exact ⟨1, 9, 4, (-1 : ℤ), by norm_num, by norm_num, by norm_num, ⟨1, by norm_num⟩⟩
  · exact ⟨0, 0, 10, 0, by norm_num, by norm_num, by norm_num, ⟨0, by norm_num⟩⟩
  · exact ⟨0, 1, 10, 0, by norm_num, by norm_num, by norm_num, ⟨0, by norm_num⟩⟩
  · exact ⟨1, 1, 10, 0, by norm_num, by norm_num, by norm_num, ⟨1, by norm_num⟩⟩
  · exact ⟨1, 2, 7, 7, by norm_num, by norm_num, by norm_num, ⟨10, by norm_num⟩⟩
  · exact ⟨0, 2, 10, 0, by norm_num, by norm_num, by norm_num, ⟨0, by norm_num⟩⟩
  · exact ⟨0, 5, 8, 4, by norm_num, by norm_num, by norm_num, ⟨8, by norm_num⟩⟩
  · exact ⟨0, 5, 9, 0, by norm_num, by norm_num, by norm_num, ⟨0, by norm_num⟩⟩
  · exact ⟨1, 9, 5, 0, by norm_num, by norm_num, by norm_num, ⟨3, by norm_num⟩⟩
  · exact ⟨1, 7, 7, 3, by norm_num, by norm_num, by norm_num, ⟨7, by norm_num⟩⟩
  · exact ⟨0, 3, 10, 0, by norm_num, by norm_num, by norm_num, ⟨0, by norm_num⟩⟩
  · exact ⟨0, 5, 9, 2, by norm_num, by norm_num, by norm_num, ⟨6, by norm_num⟩⟩
  · exact ⟨1, 10, 3, 1, by norm_num, by norm_num, by norm_num, ⟨4, by norm_num⟩⟩
  · exact ⟨4, 8, 4, 4, by norm_num, by norm_num, by norm_num, ⟨8, by norm_num⟩⟩
  · exact ⟨0, 7, 8, 0, by norm_num, by norm_num, by norm_num, ⟨0, by norm_num⟩⟩
  · exact ⟨0, 7, 8, 1, by norm_num, by norm_num, by norm_num, ⟨4, by norm_num⟩⟩
  · exact ⟨3, 3, 9, 4, by norm_num, by norm_num, by norm_num, ⟨9, by norm_num⟩⟩
  · exact ⟨0, 4, 10, 0, by norm_num, by norm_num, by norm_num, ⟨0, by norm_num⟩⟩
  · exact ⟨0, 6, 9, 0, by norm_num, by norm_num, by norm_num, ⟨0, by norm_num⟩⟩
  · exact ⟨1, 1, 10, 4, by norm_num, by norm_num, by norm_num, ⟨9, by norm_num⟩⟩
  · exact ⟨2, 5, 9, 3, by norm_num, by norm_num, by norm_num, ⟨8, by norm_num⟩⟩
  · exact ⟨0, 10, 4, 2, by norm_num, by norm_num, by norm_num, ⟨4, by norm_num⟩⟩
  · exact ⟨0, 0, 11, 0, by norm_num, by norm_num, by norm_num, ⟨0, by norm_num⟩⟩
  · exact ⟨0, 1, 11, 0, by norm_num, by norm_num, by norm_num, ⟨0, by norm_num⟩⟩
  · exact ⟨1, 1, 11, 0, by norm_num, by norm_num, by norm_num, ⟨1, by norm_num⟩⟩
  · exact ⟨1, 11, 1, (-1 : ℤ), by norm_num, by norm_num, by norm_num, ⟨3, by norm_num⟩⟩
  · exact ⟨0, 0, 10, 5, by norm_num, by norm_num, by norm_num, ⟨10, by norm_num⟩⟩
  · exact ⟨0, 1, 10, 5, by norm_num, by norm_num, by norm_num, ⟨10, by norm_num⟩⟩
  · exact ⟨1, 5, 10, 1, by norm_num, by norm_num, by norm_num, ⟨5, by norm_num⟩⟩
  · exact ⟨0, 8, 8, 0, by norm_num, by norm_num, by norm_num, ⟨0, by norm_num⟩⟩
  · exact ⟨0, 2, 10, 5, by norm_num, by norm_num, by norm_num, ⟨10, by norm_num⟩⟩
  · exact ⟨0, 3, 11, 0, by norm_num, by norm_num, by norm_num, ⟨0, by norm_num⟩⟩
  · exact ⟨1, 9, 7, 0, by norm_num, by norm_num, by norm_num, ⟨3, by norm_num⟩⟩
  · exact ⟨1, 3, 11, 1, by norm_num, by norm_num, by norm_num, ⟨5, by norm_num⟩⟩
  · exact ⟨2, 8, 8, (-1 : ℤ), by norm_num, by norm_num, by norm_num, ⟨0, by norm_num⟩⟩
  · exact ⟨0, 3, 10, 5, by norm_num, by norm_num, by norm_num, ⟨10, by norm_num⟩⟩
  · exact ⟨2, 5, 9, 5, by norm_num, by norm_num, by norm_num, ⟨10, by norm_num⟩⟩
  · exact ⟨0, 6, 10, 0, by norm_num, by norm_num, by norm_num, ⟨0, by norm_num⟩⟩
  · exact ⟨0, 4, 11, 0, by norm_num, by norm_num, by norm_num, ⟨0, by norm_num⟩⟩
  · exact ⟨1, 1, 10, 6, by norm_num, by norm_num, by norm_num, ⟨11, by norm_num⟩⟩
  · exact ⟨3, 3, 11, 0, by norm_num, by norm_num, by norm_num, ⟨3, by norm_num⟩⟩
  · exact ⟨6, 6, 8, (-2 : ℤ), by norm_num, by norm_num, by norm_num, ⟨2, by norm_num⟩⟩
  · exact ⟨0, 4, 10, 5, by norm_num, by norm_num, by norm_num, ⟨10, by norm_num⟩⟩
  · exact ⟨4, 5, 10, (-1 : ℤ), by norm_num, by norm_num, by norm_num, ⟨0, by norm_num⟩⟩
  · exact ⟨2, 11, 3, (-3 : ℤ), by norm_num, by norm_num, by norm_num, ⟨2, by norm_num⟩⟩
  · exact ⟨0, 0, 12, 0, by norm_num, by norm_num, by norm_num, ⟨0, by norm_num⟩⟩
  · exact ⟨0, 0, 9, 8, by norm_num, by norm_num, by norm_num, ⟨12, by norm_num⟩⟩
  · exact ⟨0, 1, 9, 8, by norm_num, by norm_num, by norm_num, ⟨12, by norm_num⟩⟩
  · exact ⟨1, 1, 12, 1, by norm_num, by norm_num, by norm_num, ⟨5, by norm_num⟩⟩
  · exact ⟨0, 2, 12, 0, by norm_num, by norm_num, by norm_num, ⟨0, by norm_num⟩⟩
  · exact ⟨0, 2, 9, 8, by norm_num, by norm_num, by norm_num, ⟨12, by norm_num⟩⟩
  · exact ⟨0, 5, 10, 5, by norm_num, by norm_num, by norm_num, ⟨10, by norm_num⟩⟩
  · exact ⟨1, 5, 11, 2, by norm_num, by norm_num, by norm_num, ⟨7, by norm_num⟩⟩
  · exact ⟨2, 2, 12, 0, by norm_num, by norm_num, by norm_num, ⟨2, by norm_num⟩⟩
  · exact ⟨0, 3, 12, 0, by norm_num, by norm_num, by norm_num, ⟨0, by norm_num⟩⟩
  · exact ⟨0, 3, 9, 8, by norm_num, by norm_num, by norm_num, ⟨12, by norm_num⟩⟩
  · exact ⟨3, 11, 4, (-3 : ℤ), by norm_num, by norm_num, by norm_num, ⟨3, by norm_num⟩⟩
  · exact ⟨2, 12, 2, (-2 : ℤ), by norm_num, by norm_num, by norm_num, ⟨4, by norm_num⟩⟩
  · exact ⟨0, 6, 11, 0, by norm_num, by norm_num, by norm_num, ⟨0, by norm_num⟩⟩
  · exact ⟨1, 12, 3, (-2 : ℤ), by norm_num, by norm_num, by norm_num, ⟨0, by norm_num⟩⟩
  · exact ⟨3, 7, 10, (-1 : ℤ), by norm_num, by norm_num, by norm_num, ⟨1, by norm_num⟩⟩
  · exact ⟨0, 4, 12, 0, by norm_num, by norm_num, by norm_num, ⟨0, by norm_num⟩⟩
  · exact ⟨0, 4, 9, 8, by norm_num, by norm_num, by norm_num, ⟨12, by norm_num⟩⟩
  · exact ⟨0, 9, 9, 0, by norm_num, by norm_num, by norm_num, ⟨0, by norm_num⟩⟩
  · exact ⟨1, 9, 9, 0, by norm_num, by norm_num, by norm_num, ⟨3, by norm_num⟩⟩
  · exact ⟨0, 8, 10, 0, by norm_num, by norm_num, by norm_num, ⟨0, by norm_num⟩⟩
  · exact ⟨0, 10, 8, 1, by norm_num, by norm_num, by norm_num, ⟨4, by norm_num⟩⟩
  · exact ⟨0, 9, 9, 2, by norm_num, by norm_num, by norm_num, ⟨6, by norm_num⟩⟩
  · exact ⟨2, 9, 9, 1, by norm_num, by norm_num, by norm_num, ⟨6, by norm_num⟩⟩
  · exact ⟨2, 2, 12, 4, by norm_num, by norm_num, by norm_num, ⟨10, by norm_num⟩⟩
  · exact ⟨0, 0, 13, 0, by norm_num, by norm_num, by norm_num, ⟨0, by norm_num⟩⟩
  · exact ⟨0, 1, 13, 0, by norm_num, by norm_num, by norm_num, ⟨0, by norm_num⟩⟩
  · exact ⟨1, 1, 12, 5, by norm_num, by norm_num, by norm_num, ⟨11, by norm_num⟩⟩
  · exact ⟨1, 11, 7, 1, by norm_num, by norm_num, by norm_num, ⟨5, by norm_num⟩⟩
  · exact ⟨0, 2, 13, 0, by norm_num, by norm_num, by norm_num, ⟨0, by norm_num⟩⟩
  · exact ⟨0, 7, 10, 5, by norm_num, by norm_num, by norm_num, ⟨10, by norm_num⟩⟩
  · exact ⟨1, 13, 2, (-1 : ℤ), by norm_num, by norm_num, by norm_num, ⟨3, by norm_num⟩⟩
  · exact ⟨4, 4, 12, 0, by norm_num, by norm_num, by norm_num, ⟨4, by norm_num⟩⟩
  · exact ⟨1, 4, 12, 4, by norm_num, by norm_num, by norm_num, ⟨10, by norm_num⟩⟩
  · exact ⟨0, 3, 13, 0, by norm_num, by norm_num, by norm_num, ⟨0, by norm_num⟩⟩
  · exact ⟨1, 9, 9, 4, by norm_num, by norm_num, by norm_num, ⟨9, by norm_num⟩⟩
  · exact ⟨0, 0, 12, 6, by norm_num, by norm_num, by norm_num, ⟨12, by norm_num⟩⟩
  · exact ⟨0, 1, 12, 6, by norm_num, by norm_num, by norm_num, ⟨12, by norm_num⟩⟩
  · exact ⟨1, 9, 10, 0, by norm_num, by norm_num, by norm_num, ⟨3, by norm_num⟩⟩
  · exact ⟨1, 13, 3, 2, by norm_num, by norm_num, by norm_num, ⟨5, by norm_num⟩⟩
  · exact ⟨0, 2, 12, 6, by norm_num, by norm_num, by norm_num, ⟨12, by norm_num⟩⟩
  · exact ⟨0, 4, 13, 0, by norm_num, by norm_num, by norm_num, ⟨0, by norm_num⟩⟩
  · exact ⟨0, 11, 8, 1, by norm_num, by norm_num, by norm_num, ⟨4, by norm_num⟩⟩
  · exact ⟨3, 3, 13, 0, by norm_num, by norm_num, by norm_num, ⟨3, by norm_num⟩⟩
  · exact ⟨1, 3, 13, 3, by norm_num, by norm_num, by norm_num, ⟨9, by norm_num⟩⟩
  · exact ⟨0, 3, 12, 6, by norm_num, by norm_num, by norm_num, ⟨12, by norm_num⟩⟩
  · exact ⟨4, 11, 7, (-2 : ℤ), by norm_num, by norm_num, by norm_num, ⟨4, by norm_num⟩⟩
  · exact ⟨1, 10, 9, 3, by norm_num, by norm_num, by norm_num, ⟨8, by norm_num⟩⟩
  · exact ⟨4, 12, 4, (-4 : ℤ), by norm_num, by norm_num, by norm_num, ⟨4, by norm_num⟩⟩
  · exact ⟨0, 7, 12, 0, by norm_num, by norm_num, by norm_num, ⟨0, by norm_num⟩⟩
  · exact ⟨0, 5, 13, 0, by norm_num, by norm_num, by norm_num, ⟨0, by norm_num⟩⟩
  · exact ⟨1, 1, 12, 7, by norm_num, by norm_num, by norm_num, ⟨13, by norm_num⟩⟩
  · exact ⟨0, 0, 14, 0, by norm_num, by norm_num, by norm_num, ⟨0, by norm_num⟩⟩
  · exact ⟨0, 1, 14, 0, by norm_num, by norm_num, by norm_num, ⟨0, by norm_num⟩⟩
  · exact ⟨1, 1, 14, 0, by norm_num, by norm_num, by norm_num, ⟨1, by norm_num⟩⟩
  · exact ⟨1, 14, 1, 1, by norm_num, by norm_num, by norm_num, ⟨4, by norm_num⟩⟩
  · exact ⟨0, 2, 14, 0, by norm_num, by norm_num, by norm_num, ⟨0, by norm_num⟩⟩
  · exact ⟨0, 11, 8, 4, by norm_num, by norm_num, by norm_num, ⟨8, by norm_num⟩⟩
  · exact ⟨0, 9, 11, 0, by norm_num, by norm_num, by norm_num, ⟨0, by norm_num⟩⟩
  · exact ⟨1, 9, 11, 0, by norm_num, by norm_num, by norm_num, ⟨3, by norm_num⟩⟩
  · exact ⟨2, 2, 14, 0, by norm_num, by norm_num, by norm_num, ⟨2, by norm_num⟩⟩
  · exact ⟨0, 3, 14, 0, by norm_num, by norm_num, by norm_num, ⟨0, by norm_num⟩⟩
  · exact ⟨0, 9, 10, 5, by norm_num, by norm_num, by norm_num, ⟨10, by norm_num⟩⟩
  · exact ⟨1, 10, 9, 5, by norm_num, by norm_num, by norm_num, ⟨10, by norm_num⟩⟩
  · exact ⟨0, 8, 12, 0, by norm_num, by norm_num, by norm_num, ⟨0, by norm_num⟩⟩
  · exact ⟨0, 8, 9, 8, by norm_num, by norm_num, by norm_num, ⟨12, by norm_num⟩⟩
  · exact ⟨4, 7, 12, (-1 : ℤ), by norm_num, by norm_num, by norm_num, ⟨2, by norm_num⟩⟩
  · exact ⟨9, 9, 7, 0, by norm_num, by norm_num, by norm_num, ⟨9, by norm_num⟩⟩
  · exact ⟨0, 4, 14, 0, by norm_num, by norm_num, by norm_num, ⟨0, by norm_num⟩⟩
  · exact ⟨1, 4, 14, 0, by norm_num, by norm_num, by norm_num, ⟨2, by norm_num⟩⟩
  · exact ⟨0, 13, 6, 3, by norm_num, by norm_num, by norm_num, ⟨6, by norm_num⟩⟩
  · exact ⟨1, 13, 6, 3, by norm_num, by norm_num, by norm_num, ⟨7, by norm_num⟩⟩
  · exact ⟨0, 6, 12, 6, by norm_num, by norm_num, by norm_num, ⟨12, by norm_num⟩⟩
  · exact ⟨2, 4, 14, 1, by norm_num, by norm_num, by norm_num, ⟨6, by norm_num⟩⟩
  · exact ⟨0, 7, 13, 0, by norm_num, by norm_num, by norm_num, ⟨0, by norm_num⟩⟩
  · exact ⟨5, 5, 13, 0, by norm_num, by norm_num, by norm_num, ⟨5, by norm_num⟩⟩
  · exact ⟨2, 4, 14, 2, by norm_num, by norm_num, by norm_num, ⟨8, by norm_num⟩⟩
  · exact ⟨0, 5, 14, 0, by norm_num, by norm_num, by norm_num, ⟨0, by norm_num⟩⟩
  · exact ⟨4, 13, 6, 1, by norm_num, by norm_num, by norm_num, ⟨8, by norm_num⟩⟩
  · exact ⟨1, 14, 5, (-1 : ℤ), by norm_num, by norm_num, by norm_num, ⟨2, by norm_num⟩⟩
  · exact ⟨0, 12, 8, 4, by norm_num, by norm_num, by norm_num, ⟨8, by norm_num⟩⟩
  · exact ⟨0, 0, 15, 0, by norm_num, by norm_num, by norm_num, ⟨0, by norm_num⟩⟩
  · exact ⟨0, 1, 15, 0, by norm_num, by norm_num, by norm_num, ⟨0, by norm_num⟩⟩
  · exact ⟨1, 1, 15, 0, by norm_num, by norm_num, by norm_num, ⟨1, by norm_num⟩⟩
  · exact ⟨3, 13, 7, (-1 : ℤ), by norm_num, by norm_num, by norm_num, ⟨5, by norm_num⟩⟩
  · exact ⟨0, 2, 15, 0, by norm_num, by norm_num, by norm_num, ⟨0, by norm_num⟩⟩
  · exact ⟨0, 15, 2, 1, by norm_num, by norm_num, by norm_num, ⟨2, by norm_num⟩⟩
  · exact ⟨5, 6, 13, (-1 : ℤ), by norm_num, by norm_num, by norm_num, ⟨2, by norm_num⟩⟩
  · exact ⟨0, 6, 14, 0, by norm_num, by norm_num, by norm_num, ⟨0, by norm_num⟩⟩
  · exact ⟨0, 8, 13, 0, by norm_num, by norm_num, by norm_num, ⟨0, by norm_num⟩⟩
  · exact ⟨0, 3, 15, 0, by norm_num, by norm_num, by norm_num, ⟨0, by norm_num⟩⟩
  · exact ⟨1, 9, 12, 3, by norm_num, by norm_num, by norm_num, ⟨9, by norm_num⟩⟩
  · exact ⟨1, 15, 3, (-1 : ℤ), by norm_num, by norm_num, by norm_num, ⟨3, by norm_num⟩⟩
  · exact ⟨2, 2, 15, 2, by norm_num, by norm_num, by norm_num, ⟨8, by norm_num⟩⟩
  · exact ⟨1, 4, 14, 5, by norm_num, by norm_num, by norm_num, ⟨12, by norm_num⟩⟩
  · exact ⟨2, 3, 15, 1, by norm_num, by norm_num, by norm_num, ⟨6, by norm_num⟩⟩
  · exact ⟨2, 14, 6, (-2 : ℤ), by norm_num, by norm_num, by norm_num, ⟨2, by norm_num⟩⟩
  · exact ⟨0, 4, 15, 0, by norm_num, by norm_num, by norm_num, ⟨0, by norm_num⟩⟩
  · exact ⟨0, 11, 11, 0, by norm_num, by norm_num, by norm_num, ⟨0, by norm_num⟩⟩
  · exact ⟨1, 1, 15, 4, by norm_num, by norm_num, by norm_num, ⟨11, by norm_num⟩⟩
  · exact ⟨0, 8, 12, 6, by norm_num, by norm_num, by norm_num, ⟨12, by norm_num⟩⟩
  · exact ⟨0, 0, 14, 7, by norm_num, by norm_num, by norm_num, ⟨14, by norm_num⟩⟩
  · exact ⟨0, 1, 14, 7, by norm_num, by norm_num, by norm_num, ⟨14, by norm_num⟩⟩
  · exact ⟨1, 5, 11, 10, by norm_num, by norm_num, by norm_num, ⟨15, by norm_num⟩⟩
  · exact ⟨6, 8, 12, (-2 : ℤ), by norm_num, by norm_num, by norm_num, ⟨0, by norm_num⟩⟩
  · exact ⟨0, 2, 14, 7, by norm_num, by norm_num, by norm_num, ⟨14, by norm_num⟩⟩
  · exact ⟨0, 5, 15, 0, by norm_num, by norm_num, by norm_num, ⟨0, by norm_num⟩⟩
  · exact ⟨1, 9, 13, 0, by norm_num, by norm_num, by norm_num, ⟨3, by norm_num⟩⟩
  · exact ⟨1, 15, 5, 1, by norm_num, by norm_num, by norm_num, ⟨5, by norm_num⟩⟩
  · exact ⟨2, 14, 7, (-2 : ℤ), by norm_num, by norm_num, by norm_num, ⟨0, by norm_num⟩⟩
  · exact ⟨0, 3, 14, 7, by norm_num, by norm_num, by norm_num, ⟨14, by norm_num⟩⟩
  · exact ⟨1, 13, 9, 2, by norm_num, by norm_num, by norm_num, ⟨7, by norm_num⟩⟩
  · exact ⟨0, 0, 16, 0, by norm_num, by norm_num, by norm_num, ⟨0, by norm_num⟩⟩
  · exact ⟨0, 1, 16, 0, by norm_num, by norm_num, by norm_num, ⟨0, by norm_num⟩⟩
  · exact ⟨1, 1, 16, 0, by norm_num, by norm_num, by norm_num, ⟨1, by norm_num⟩⟩
  · exact ⟨5, 13, 7, 4, by norm_num, by norm_num, by norm_num, ⟨11, by norm_num⟩⟩
  · exact ⟨0, 0, 16, 2, by norm_num, by norm_num, by norm_num, ⟨8, by norm_num⟩⟩
  · exact ⟨0, 1, 16, 2, by norm_num, by norm_num, by norm_num, ⟨8, by norm_num⟩⟩
  · exact ⟨1, 1, 14, 8, by norm_num, by norm_num, by norm_num, ⟨15, by norm_num⟩⟩
  · exact ⟨1, 6, 15, 1, by norm_num, by norm_num, by norm_num, ⟨6, by norm_num⟩⟩
  · exact ⟨0, 2, 16, 2, by norm_num, by norm_num, by norm_num, ⟨8, by norm_num⟩⟩
  · exact ⟨0, 3, 16, 0, by norm_num, by norm_num, by norm_num, ⟨0, by norm_num⟩⟩
  · exact ⟨0, 11, 9, 8, by norm_num, by norm_num, by norm_num, ⟨12, by norm_num⟩⟩
  · exact ⟨3, 11, 11, 4, by norm_num, by norm_num, by norm_num, ⟨11, by norm_num⟩⟩
  · exact ⟨1, 11, 11, 5, by norm_num, by norm_num, by norm_num, ⟨11, by norm_num⟩⟩
  · exact ⟨0, 3, 16, 2, by norm_num, by norm_num, by norm_num, ⟨8, by norm_num⟩⟩
  · exact ⟨0, 5, 14, 7, by norm_num, by norm_num, by norm_num, ⟨14, by norm_num⟩⟩
  · exact ⟨1, 10, 13, 1, by norm_num, by norm_num, by norm_num, ⟨6, by norm_num⟩⟩
  · exact ⟨0, 4, 16, 0, by norm_num, by norm_num, by norm_num, ⟨0, by norm_num⟩⟩
  · exact ⟨1, 4, 16, 0, by norm_num, by norm_num, by norm_num, ⟨2, by norm_num⟩⟩
  · exact ⟨0, 7, 15, 0, by norm_num, by norm_num, by norm_num, ⟨0, by norm_num⟩⟩
  · exact ⟨3, 11, 12, (-1 : ℤ), by norm_num, by norm_num, by norm_num, ⟨3, by norm_num⟩⟩
  · exact ⟨0, 4, 16, 2, by norm_num, by norm_num, by norm_num, ⟨8, by norm_num⟩⟩
  · exact ⟨0, 9, 14, 0, by norm_num, by norm_num, by norm_num, ⟨0, by norm_num⟩⟩
  · exact ⟨1, 9, 14, 0, by norm_num, by norm_num, by norm_num, ⟨3, by norm_num⟩⟩
  · exact ⟨2, 15, 7, (-1 : ℤ), by norm_num, by norm_num, by norm_num, ⟨4, by norm_num⟩⟩
  · exact ⟨0, 10, 12, 6, by norm_num, by norm_num, by norm_num, ⟨12, by norm_num⟩⟩
  · exact ⟨0, 5, 16, 0, by norm_num, by norm_num, by norm_num, ⟨0, by norm_num⟩⟩
  · exact ⟨1, 4, 16, 3, by norm_num, by norm_num, by norm_num, ⟨10, by norm_num⟩⟩
  · exact ⟨7, 7, 11, 8, by norm_num, by norm_num, by norm_num, ⟨15, by norm_num⟩⟩
  · exact ⟨2, 12, 10, 6, by norm_num, by norm_num, by norm_num, ⟨12, by norm_num⟩⟩
  · exact ⟨0, 5, 16, 2, by norm_num, by norm_num, by norm_num, ⟨8, by norm_num⟩⟩
  · exact ⟨1, 16, 5, 2, by norm_num, by norm_num, by norm_num, ⟨6, by norm_num⟩⟩
  · exact ⟨1, 13, 9, 6, by norm_num, by norm_num, by norm_num, ⟨11, by norm_num⟩⟩
  · exact ⟨0, 12, 12, 0, by norm_num, by norm_num, by norm_num, ⟨0, by norm_num⟩⟩
  · exact ⟨0, 0, 17, 0, by norm_num, by norm_num, by norm_num, ⟨0, by norm_num⟩⟩
  · exact ⟨0, 1, 17, 0, by norm_num, by norm_num, by norm_num, ⟨0, by norm_num⟩⟩
  · exact ⟨1, 1, 17, 0, by norm_num, by norm_num, by norm_num, ⟨1, by norm_num⟩⟩
  · exact ⟨0, 6, 16, 0, by norm_num, by norm_num, by norm_num, ⟨0, by norm_num⟩⟩
  · exact ⟨0, 2, 17, 0, by norm_num, by norm_num, by norm_num, ⟨0, by norm_num⟩⟩
  · exact ⟨0, 7, 14, 7, by norm_num, by norm_num, by norm_num, ⟨14, by norm_num⟩⟩
  · exact ⟨1, 2, 17, 1, by norm_num, by norm_num, by norm_num, ⟨6, by norm_num⟩⟩
  · exact ⟨0, 6, 16, 2, by norm_num, by norm_num, by norm_num, ⟨8, by norm_num⟩⟩
  · exact ⟨2, 2, 17, 0, by norm_num, by norm_num, by norm_num, ⟨2, by norm_num⟩⟩
  · exact ⟨0, 3, 17, 0, by norm_num, by norm_num, by norm_num, ⟨0, by norm_num⟩⟩
  · exact ⟨3, 3, 16, 5, by norm_num, by norm_num, by norm_num, ⟨13, by norm_num⟩⟩
  · exact ⟨1, 3, 13, 11, by norm_num, by norm_num, by norm_num, ⟨17, by norm_num⟩⟩
