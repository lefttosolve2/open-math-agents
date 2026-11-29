import OMAStatements.S_mse_608898

theorem OMA.solution : type_of% @OMA.S_mse_608898.main := by
  refine ⟨?_,by decide,by decide,by decide⟩
  intro j
  constructor
  · rintro ⟨t,ht,ht',he⟩
    have jl : (0:ℚ) < j := by linarith
    have ju : (j:ℚ) < 97 := by linarith
    have jl' : (0:ℤ) < j := by exact_mod_cast jl
    have ju' : j < 97 := by exact_mod_cast ju
    omega
  · rintro ⟨jl,ju⟩
    have jl' : (1:ℚ) ≤ j := by exact_mod_cast jl
    have ju' : (j:ℚ) ≤ 96 := by exact_mod_cast ju
    exact ⟨(50*(j:ℚ)-1)/49,by linarith,by linarith,by ring⟩