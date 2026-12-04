import OMAStatements.S_mo_321862

theorem OMA.solution : type_of% @OMA.S_mo_321862.main := by
  constructor
  · intro n hn
    rcases Finset.mem_Icc.mp hn with ⟨hn1, hn2⟩
    interval_cases n <;> norm_num
  · intro a ha b hb hab
    simp only [Set.mem_Icc] at ha hb
    have ha' : a ≤ a ^ 2 := by nlinarith
    have hb' : b ≤ b ^ 2 := by nlinarith
    zify [ha', hb'] at hab
    have hmul : ((a : ℤ) - (b : ℤ)) * ((a : ℤ) + (b : ℤ) - 1) = 0 := by linarith
    rcases mul_eq_zero.mp hmul with h1 | h2 <;> omega
