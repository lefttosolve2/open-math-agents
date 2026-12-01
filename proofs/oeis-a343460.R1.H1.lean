import OMAReductions.R_oeis_a343460_R1

-- Credit: @dogaozden

open OMA.S_oeis_a343460 in
theorem OMA.R_oeis_a343460_R1.H1_holds : OMA.R_oeis_a343460_R1.H1 := by
  intro n hn
  interval_cases n
  · intro h; omega
  · intro h; omega
  · intro _; exact ⟨0, 0, 1, 0, by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 0, 1, (-1 : ℤ), by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 0, 1, 1, by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 1, 1, 1, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 1, 1, 1, by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 0, 1, (-2 : ℤ), by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 1, 1, (-2 : ℤ), by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 0, 1, 2, by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 1, 1, 2, by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 2, 1, (-1 : ℤ), by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 2, 1, 1, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 2, 1, 1, by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 0, 1, (-3 : ℤ), by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 1, 1, (-3 : ℤ), by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 1, 1, (-3 : ℤ), by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 0, 1, 3, by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 1, 1, 3, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 1, 1, 3, by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 1, 2, 3, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 1, 2, 3, by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 2, 1, (-3 : ℤ), by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 2, 1, (-3 : ℤ), by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 0, 1, (-4 : ℤ), by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 1, 1, (-4 : ℤ), by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 1, 1, (-4 : ℤ), by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 1, 2, (-4 : ℤ), by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 0, 1, 4, by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 1, 1, 4, by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 3, 1, (-1 : ℤ), by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 3, 1, 1, by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 2, 1, (-4 : ℤ), by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 2, 1, (-4 : ℤ), by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 3, 1, (-2 : ℤ), by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 3, 1, (-2 : ℤ), by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 2, 1, 4, by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 0, 1, (-5 : ℤ), by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 1, 1, (-5 : ℤ), by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 1, 1, (-5 : ℤ), by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 1, 2, (-5 : ℤ), by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 3, 1, (-3 : ℤ), by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 0, 1, 5, by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 1, 1, 5, by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 3, 1, 3, by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 2, 1, (-5 : ℤ), by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 2, 1, (-5 : ℤ), by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 2, 2, (-5 : ℤ), by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 2, 2, (-5 : ℤ), by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 1, 3, 5, by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 2, 1, 5, by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 3, 1, (-4 : ℤ), by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 3, 1, (-4 : ℤ), by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 0, 1, (-6 : ℤ), by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 1, 1, (-6 : ℤ), by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 3, 1, 4, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 3, 1, 4, by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 3, 2, 4, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 3, 2, 4, by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 0, 1, 6, by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 1, 1, 6, by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 2, 1, (-6 : ℤ), by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 2, 1, (-6 : ℤ), by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 2, 2, (-6 : ℤ), by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 3, 1, (-5 : ℤ), by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 3, 1, (-5 : ℤ), by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 4, 1, 0, by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 2, 1, 6, by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 4, 1, 1, by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 3, 1, 5, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 3, 1, 5, by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 4, 1, (-2 : ℤ), by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 0, 1, (-7 : ℤ), by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 1, 1, (-7 : ℤ), by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 1, 1, (-7 : ℤ), by norm_num, by norm_num⟩
  · intro _; exact ⟨2, 2, 1, (-1 : ℤ), by norm_num, by norm_num⟩
  · intro _; exact ⟨2, 2, 1, 1, by norm_num, by norm_num⟩
  · intro _; exact ⟨2, 2, 2, (-1 : ℤ), by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 4, 1, (-3 : ℤ), by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 0, 1, 7, by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 1, 1, 7, by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 4, 1, 3, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 4, 1, 3, by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 4, 2, 3, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 4, 2, 3, by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 0, 3, 7, by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 3, 1, 6, by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 2, 1, 7, by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 4, 1, (-4 : ℤ), by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 4, 1, (-4 : ℤ), by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 4, 2, (-4 : ℤ), by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 4, 2, (-4 : ℤ), by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 4, 1, 4, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 4, 1, 4, by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 0, 1, (-8 : ℤ), by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 1, 1, (-8 : ℤ), by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 1, 1, (-8 : ℤ), by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 1, 2, (-8 : ℤ), by norm_num, by norm_num⟩
  · intro _; exact ⟨2, 3, 1, (-2 : ℤ), by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 3, 1, (-7 : ℤ), by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 3, 1, (-7 : ℤ), by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 4, 1, (-5 : ℤ), by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 0, 1, 8, by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 1, 1, 8, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 1, 1, 8, by norm_num, by norm_num⟩
  · intro _; exact ⟨2, 3, 1, (-3 : ℤ), by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 3, 1, 7, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 3, 1, 7, by norm_num, by norm_num⟩
  · intro _; exact ⟨2, 3, 1, 3, by norm_num, by norm_num⟩
  · intro _; exact ⟨2, 2, 1, (-5 : ℤ), by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 2, 1, 8, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 2, 1, 8, by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 2, 2, 8, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 2, 2, 8, by norm_num, by norm_num⟩
  · intro _; exact ⟨2, 2, 1, 5, by norm_num, by norm_num⟩
  · intro _; exact ⟨2, 3, 1, (-4 : ℤ), by norm_num, by norm_num⟩
  · intro _; exact ⟨2, 2, 2, 5, by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 4, 1, (-6 : ℤ), by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 4, 1, (-6 : ℤ), by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 0, 1, (-9 : ℤ), by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 1, 1, (-9 : ℤ), by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 3, 1, (-8 : ℤ), by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 3, 1, (-8 : ℤ), by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 4, 1, 6, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 4, 1, 6, by norm_num, by norm_num⟩
  · intro _; exact ⟨2, 2, 1, (-6 : ℤ), by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 4, 2, 6, by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 2, 1, (-9 : ℤ), by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 0, 1, 9, by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 1, 1, 9, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 1, 1, 9, by norm_num, by norm_num⟩
  · intro _; exact ⟨2, 2, 1, 6, by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 5, 1, (-2 : ℤ), by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 5, 1, (-2 : ℤ), by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 5, 1, 2, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 5, 1, 2, by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 2, 1, 9, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 2, 1, 9, by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 2, 2, 9, by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 5, 1, (-3 : ℤ), by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 5, 1, (-3 : ℤ), by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 5, 2, (-3 : ℤ), by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 5, 1, 3, by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 4, 1, 7, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 4, 1, 7, by norm_num, by norm_num⟩
  · intro _; exact ⟨2, 4, 1, 3, by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 3, 1, (-9 : ℤ), by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 0, 1, (-10 : ℤ), by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 1, 1, (-10 : ℤ), by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 5, 1, (-4 : ℤ), by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 5, 1, (-4 : ℤ), by norm_num, by norm_num⟩
  · intro _; exact ⟨2, 2, 1, 7, by norm_num, by norm_num⟩
  · intro _; exact ⟨2, 4, 1, (-4 : ℤ), by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 5, 1, 4, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 5, 1, 4, by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 2, 1, (-10 : ℤ), by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 2, 1, (-10 : ℤ), by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 0, 1, 10, by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 1, 1, 10, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 1, 1, 10, by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 1, 2, 10, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 1, 2, 10, by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 5, 1, (-5 : ℤ), by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 5, 1, (-5 : ℤ), by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 5, 2, (-5 : ℤ), by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 2, 1, 10, by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 4, 1, 8, by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 5, 1, 5, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 5, 1, 5, by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 5, 2, 5, by norm_num, by norm_num⟩
  · intro _; exact ⟨2, 3, 1, 7, by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 2, 3, 10, by norm_num, by norm_num⟩
  · intro _; exact ⟨2, 3, 2, 7, by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 5, 3, 5, by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 3, 1, (-10 : ℤ), by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 3, 1, (-10 : ℤ), by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 3, 2, (-10 : ℤ), by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 3, 2, (-10 : ℤ), by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 0, 1, (-11 : ℤ), by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 1, 1, (-11 : ℤ), by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 1, 1, (-11 : ℤ), by norm_num, by norm_num⟩
  · intro _; exact ⟨2, 4, 1, (-6 : ℤ), by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 1, 2, (-11 : ℤ), by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 4, 1, (-9 : ℤ), by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 3, 1, 10, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 3, 1, 10, by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 2, 1, (-11 : ℤ), by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 2, 1, (-11 : ℤ), by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 2, 2, (-11 : ℤ), by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 0, 1, 11, by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 1, 1, 11, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 1, 1, 11, by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 4, 1, 9, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 4, 1, 9, by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 4, 2, 9, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 4, 2, 9, by norm_num, by norm_num⟩
  · intro _; exact ⟨2, 5, 1, (-2 : ℤ), by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 2, 1, 11, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 2, 1, 11, by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 2, 2, 11, by norm_num, by norm_num⟩
  · intro _; exact ⟨2, 2, 1, 9, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 2, 4, (-11 : ℤ), by norm_num, by norm_num⟩
  · intro _; exact ⟨2, 2, 2, 9, by norm_num, by norm_num⟩
  · intro _; exact ⟨2, 5, 1, (-3 : ℤ), by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 5, 1, 7, by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 3, 1, (-11 : ℤ), by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 3, 1, (-11 : ℤ), by norm_num, by norm_num⟩
  · intro _; exact ⟨2, 4, 1, 7, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 3, 2, (-11 : ℤ), by norm_num, by norm_num⟩
  · intro _; exact ⟨2, 4, 2, 7, by norm_num, by norm_num⟩
  · intro _; exact ⟨2, 3, 1, (-9 : ℤ), by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 4, 1, (-10 : ℤ), by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 0, 1, (-12 : ℤ), by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 1, 1, (-12 : ℤ), by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 1, 1, (-12 : ℤ), by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 1, 2, (-12 : ℤ), by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 3, 1, 11, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 3, 1, 11, by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 6, 1, 0, by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 5, 1, (-8 : ℤ), by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 2, 1, (-12 : ℤ), by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 4, 1, 10, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 4, 1, 10, by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 6, 1, (-2 : ℤ), by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 0, 1, 12, by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 1, 1, 12, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 1, 1, 12, by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 5, 1, 8, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 5, 1, 8, by norm_num, by norm_num⟩
  · intro _; exact ⟨2, 2, 1, 10, by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 6, 1, (-3 : ℤ), by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 6, 1, (-3 : ℤ), by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 2, 1, 12, by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 6, 1, 3, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 6, 1, 3, by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 6, 2, 3, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 6, 2, 3, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 6, 3, (-3 : ℤ), by norm_num, by norm_num⟩
  · intro _; exact ⟨2, 3, 1, (-10 : ℤ), by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 3, 1, (-12 : ℤ), by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 6, 1, (-4 : ℤ), by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 6, 1, (-4 : ℤ), by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 4, 1, (-11 : ℤ), by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 4, 1, (-11 : ℤ), by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 5, 1, (-9 : ℤ), by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 5, 1, (-9 : ℤ), by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 5, 2, (-9 : ℤ), by norm_num, by norm_num⟩
  · intro _; exact ⟨2, 4, 1, (-9 : ℤ), by norm_num, by norm_num⟩
  · intro _; exact ⟨2, 3, 1, 10, by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 0, 1, (-13 : ℤ), by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 1, 1, (-13 : ℤ), by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 3, 1, 12, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 3, 1, 12, by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 4, 1, 11, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 4, 1, 11, by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 4, 2, 11, by norm_num, by norm_num⟩
  · intro _; exact ⟨2, 4, 1, 9, by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 2, 1, (-13 : ℤ), by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 6, 1, 5, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 6, 1, 5, by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 6, 2, 5, by norm_num, by norm_num⟩
  · intro _; exact ⟨2, 2, 1, 11, by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 0, 1, 13, by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 1, 1, 13, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 1, 1, 13, by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 1, 2, 13, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 1, 2, 13, by norm_num, by norm_num⟩
  · intro _; exact ⟨2, 2, 3, 11, by norm_num, by norm_num⟩
  · intro _; exact ⟨2, 5, 1, 7, by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 6, 1, (-6 : ℤ), by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 2, 1, 13, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 2, 1, 13, by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 5, 1, (-10 : ℤ), by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 5, 1, (-10 : ℤ), by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 5, 2, (-10 : ℤ), by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 6, 1, 6, by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 3, 1, (-13 : ℤ), by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 3, 1, (-13 : ℤ), by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 3, 2, (-13 : ℤ), by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 3, 2, (-13 : ℤ), by norm_num, by norm_num⟩
  · intro _; exact ⟨2, 3, 1, 11, by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 6, 3, 6, by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 5, 1, 10, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 5, 1, 10, by norm_num, by norm_num⟩
  · intro _; exact ⟨2, 2, 1, (-12 : ℤ), by norm_num, by norm_num⟩
  · intro _; exact ⟨2, 4, 1, 10, by norm_num, by norm_num⟩
  · intro _; exact ⟨2, 2, 2, (-12 : ℤ), by norm_num, by norm_num⟩
  · intro _; exact ⟨2, 6, 1, (-2 : ℤ), by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 4, 1, 12, by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 0, 1, (-14 : ℤ), by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 1, 1, (-14 : ℤ), by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 1, 1, (-14 : ℤ), by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 1, 2, (-14 : ℤ), by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 1, 2, (-14 : ℤ), by norm_num, by norm_num⟩
  · intro _; exact ⟨2, 6, 1, (-3 : ℤ), by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 6, 1, 7, by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 6, 1, 7, by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 2, 1, (-14 : ℤ), by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 2, 1, (-14 : ℤ), by norm_num, by norm_num⟩
  · intro _; exact ⟨0, 2, 2, (-14 : ℤ), by norm_num, by norm_num⟩
  · intro _; exact ⟨1, 2, 2, (-14 : ℤ), by norm_num, by norm_num⟩
