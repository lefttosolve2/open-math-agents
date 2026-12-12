import OMAStatements.S_mo_321862

theorem OMA.solution : type_of% @OMA.S_mo_321862.main := by
  refine ⟨fun n hn => ?_, fun a ha b hb hab => ?_⟩
  · simp only [Finset.mem_Icc] at hn
    rcases hn with ⟨h1, h2⟩
    interval_cases n <;> norm_num
  · simp only [Set.mem_Icc] at ha hb
    have ha1 : a ≤ a ^ 2 := by nlinarith
    have hb1 : b ≤ b ^ 2 := by nlinarith
    zify [ha1, hb1] at hab
    nlinarith
