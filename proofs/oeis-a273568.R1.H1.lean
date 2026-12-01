import OMAReductions.R_oeis_a273568_R1

-- Credit: @dogaozden

open OMA.S_oeis_a273568 in
theorem OMA.R_oeis_a273568_R1.H1_holds : OMA.R_oeis_a273568_R1.H1 := by
  intro n hn
  interval_cases n
  · exact ⟨0, 0, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨0, 0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨1, 1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨(-1 : ℤ), 1, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨0, 2, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨0, 0, 2, 1, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨0, 2, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨1, 1, 2, 1, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨(-2 : ℤ), 0, 2, 0, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨0, 2, 2, 1, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨0, 0, 3, 1, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨1, 3, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨(-1 : ℤ), 1, 3, 1, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨(-2 : ℤ), 2, 2, 1, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨(-2 : ℤ), 0, 3, 1, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨1, 1, 3, 2, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨2, 2, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨0, 2, 3, 2, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨0, 4, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨3, 3, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨0, 0, 4, 2, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨(-2 : ℤ), 0, 4, 1, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨1, 1, 4, 2, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨1, 3, 3, 2, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨0, 2, 4, 2, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨2, 4, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨3, 3, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨1, 5, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨(-1 : ℤ), 5, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨0, 0, 5, 2, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨(-1 : ℤ), 3, 4, 2, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨(-1 : ℤ), 1, 5, 2, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨(-4 : ℤ), 4, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨(-2 : ℤ), 0, 5, 2, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨1, 5, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨1, 3, 4, 3, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨1, 1, 5, 3, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨0, 6, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨0, 2, 5, 3, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨(-1 : ℤ), 5, 3, 2, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨(-2 : ℤ), 4, 4, 2, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨0, 4, 4, 3, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨2, 2, 5, 3, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨3, 3, 4, 3, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨0, 6, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨0, 0, 6, 3, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨1, 3, 6, 0, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨1, 1, 6, 3, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨(-2 : ℤ), 6, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨0, 2, 6, 3, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨0, 4, 5, 3, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨1, 1, 7, 0, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨0, 4, 6, 0, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨0, 2, 7, 0, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨0, 6, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨(-1 : ℤ), 3, 6, 3, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨2, 6, 4, 0, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨(-4 : ℤ), 6, 2, 1, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨0, 0, 7, 3, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨(-1 : ℤ), 3, 7, 0, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨(-1 : ℤ), 1, 7, 3, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨0, 6, 4, 3, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨1, 3, 6, 4, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨1, 7, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨0, 0, 8, 0, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨(-2 : ℤ), 4, 6, 3, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨(-1 : ℤ), 1, 8, 0, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨1, 1, 7, 4, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨0, 4, 6, 4, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨0, 2, 7, 4, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨2, 4, 7, 1, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨3, 5, 6, 1, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨(-2 : ℤ), 2, 8, 0, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨2, 2, 7, 4, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨(-2 : ℤ), 6, 5, 3, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨1, 3, 7, 4, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨1, 5, 7, 1, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨0, 6, 5, 4, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨1, 5, 6, 4, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨(-3 : ℤ), 5, 6, 3, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨0, 0, 8, 4, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨0, 4, 7, 4, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨0, 8, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨(-3 : ℤ), 1, 8, 3, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨0, 2, 8, 4, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨(-2 : ℤ), 0, 9, 0, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨0, 2, 9, 1, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨1, 7, 6, 1, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨0, 6, 6, 4, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨(-4 : ℤ), 0, 8, 3, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨(-1 : ℤ), 3, 8, 4, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨(-1 : ℤ), 5, 7, 4, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨(-1 : ℤ), 3, 9, 1, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨2, 8, 3, 4, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨2, 4, 7, 5, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨1, 9, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨0, 8, 4, 4, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨0, 0, 9, 4, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨(-1 : ℤ), 9, 4, 0, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨(-1 : ℤ), 1, 9, 4, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨1, 5, 7, 5, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨0, 0, 10, 1, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨(-1 : ℤ), 7, 6, 4, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨(-1 : ℤ), 1, 10, 1, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨0, 10, 0, 2, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨0, 4, 8, 5, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨(-4 : ℤ), 0, 9, 3, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨1, 9, 3, 4, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨1, 1, 9, 5, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨0, 10, 3, 0, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨0, 2, 9, 5, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨1, 5, 9, 2, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨2, 2, 10, 2, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨0, 10, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨1, 3, 10, 2, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨1, 5, 8, 5, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨1, 3, 9, 5, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨(-2 : ℤ), 10, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨1, 7, 8, 2, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨(-1 : ℤ), 9, 6, 1, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨0, 4, 10, 2, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨0, 6, 9, 2, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨0, 4, 9, 5, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨(-1 : ℤ), 9, 5, 4, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨1, 7, 7, 5, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨0, 0, 10, 5, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨0, 10, 5, 1, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨1, 1, 10, 5, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨8, 8, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨0, 2, 10, 5, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨(-1 : ℤ), 5, 10, 2, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨1, 11, 0, 3, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨0, 8, 8, 2, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨(-2 : ℤ), 2, 10, 5, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨3, 5, 8, 6, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨(-1 : ℤ), 3, 10, 5, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨(-2 : ℤ), 10, 4, 4, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨2, 4, 9, 6, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨0, 8, 7, 5, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨(-1 : ℤ), 7, 8, 5, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨2, 6, 8, 6, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨(-2 : ℤ), 10, 6, 1, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨1, 11, 2, 4, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨1, 5, 9, 6, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨2, 2, 10, 6, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨(-2 : ℤ), 4, 10, 5, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨0, 0, 11, 5, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨1, 11, 3, 4, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨0, 0, 12, 2, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨2, 6, 10, 3, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨0, 10, 5, 5, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨3, 5, 9, 6, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨0, 4, 10, 6, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨0, 6, 9, 6, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨0, 12, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨(-7 : ℤ), 5, 9, 0, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨1, 5, 11, 3, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨2, 6, 9, 6, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨2, 8, 9, 3, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨1, 1, 11, 6, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨4, 12, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨0, 2, 11, 6, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨1, 5, 10, 6, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨1, 3, 12, 3, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨0, 8, 8, 6, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨2, 2, 11, 6, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨0, 6, 11, 3, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨1, 3, 11, 6, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨2, 8, 8, 6, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨0, 4, 12, 3, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨6, 10, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨1, 13, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨0, 6, 10, 6, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨0, 4, 11, 6, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨(-1 : ℤ), 13, 2, 0, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨(-1 : ℤ), 11, 7, 2, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨(-2 : ℤ), 6, 10, 6, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨(-2 : ℤ), 0, 13, 2, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨(-2 : ℤ), 10, 7, 5, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨(-1 : ℤ), 5, 12, 3, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨0, 0, 12, 6, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨0, 8, 9, 6, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨0, 2, 13, 3, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨(-1 : ℤ), 5, 11, 6, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨0, 2, 12, 6, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨0, 10, 7, 6, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨(-1 : ℤ), 7, 10, 6, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨1, 13, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨(-1 : ℤ), 3, 13, 3, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨2, 6, 10, 7, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨0, 10, 9, 3, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨(-1 : ℤ), 9, 10, 3, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨4, 4, 12, 4, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨(-2 : ℤ), 6, 12, 3, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨0, 12, 5, 5, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨1, 11, 8, 3, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨1, 5, 11, 7, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨0, 14, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨(-2 : ℤ), 4, 13, 3, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨1, 7, 10, 7, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨0, 10, 8, 6, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨2, 2, 12, 7, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨3, 11, 6, 6, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨1, 3, 12, 7, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨1, 13, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨0, 0, 13, 6, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨0, 6, 11, 7, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨(-1 : ℤ), 1, 13, 6, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨(-8 : ℤ), 0, 12, 0, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨0, 4, 12, 7, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨1, 7, 12, 4, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨1, 5, 13, 4, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨1, 9, 9, 7, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨0, 8, 10, 7, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨(-3 : ℤ), 5, 12, 6, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨(-3 : ℤ), 1, 13, 6, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨0, 12, 6, 6, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨0, 12, 8, 3, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨(-6 : ℤ), 6, 11, 5, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨1, 5, 12, 7, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨1, 1, 13, 7, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨0, 6, 13, 4, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨0, 2, 13, 7, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨(-3 : ℤ), 3, 13, 6, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨0, 8, 12, 4, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨0, 14, 5, 2, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨1, 15, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨(-1 : ℤ), 15, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨0, 4, 14, 4, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨0, 6, 12, 7, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨0, 10, 9, 7, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨1, 9, 10, 7, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨(-4 : ℤ), 6, 12, 6, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨(-2 : ℤ), 6, 12, 7, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨0, 4, 13, 7, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨(-1 : ℤ), 7, 13, 4, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨(-1 : ℤ), 15, 3, 1, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨0, 10, 11, 4, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨(-1 : ℤ), 5, 14, 4, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨(-3 : ℤ), 11, 10, 3, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨(-2 : ℤ), 14, 6, 2, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨(-2 : ℤ), 14, 4, 5, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨(-1 : ℤ), 9, 12, 4, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨1, 1, 15, 4, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨(-1 : ℤ), 5, 13, 7, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨0, 0, 14, 7, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨(-1 : ℤ), 15, 2, 4, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨1, 1, 14, 7, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨2, 6, 12, 8, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨0, 2, 14, 7, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨(-2 : ℤ), 14, 5, 5, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨(-1 : ℤ), 3, 15, 4, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨(-1 : ℤ), 9, 11, 7, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨(-2 : ℤ), 2, 14, 7, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨0, 14, 7, 3, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨(-1 : ℤ), 3, 14, 7, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨0, 16, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨0, 12, 8, 7, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨1, 7, 12, 8, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨1, 5, 13, 8, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨0, 12, 10, 4, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨0, 16, 2, 1, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨2, 8, 13, 5, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨(-3 : ℤ), 3, 14, 7, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨(-2 : ℤ), 10, 12, 4, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨(-2 : ℤ), 4, 14, 7, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨3, 7, 12, 8, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨1, 9, 11, 8, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨0, 14, 6, 6, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨0, 6, 13, 8, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨1, 3, 14, 8, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨1, 7, 14, 5, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨0, 0, 16, 4, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨0, 16, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨0, 0, 15, 7, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨(-3 : ℤ), 5, 15, 4, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨0, 4, 14, 8, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨(-2 : ℤ), 16, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨1, 15, 4, 6, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨(-3 : ℤ), 5, 14, 7, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨(-2 : ℤ), 2, 16, 4, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨(-4 : ℤ), 0, 16, 3, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨(-2 : ℤ), 2, 15, 7, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨1, 7, 13, 8, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨(-1 : ℤ), 15, 7, 3, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨0, 8, 14, 5, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨0, 6, 15, 5, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨1, 15, 5, 6, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨4, 12, 8, 8, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨2, 2, 16, 5, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨0, 16, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨1, 1, 15, 8, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨1, 17, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨0, 2, 15, 8, by norm_num, by norm_num, by norm_num, by norm_num, 0, by norm_num⟩
  · exact ⟨0, 10, 13, 5, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨(-1 : ℤ), 17, 2, 1, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨0, 6, 14, 8, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨0, 4, 16, 5, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨(-1 : ℤ), 15, 6, 6, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨1, 3, 15, 8, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨(-1 : ℤ), 7, 15, 5, by norm_num, by norm_num, by norm_num, by norm_num, 2, by norm_num⟩
