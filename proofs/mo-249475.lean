import OMAStatements.S_mo_249475

theorem OMA.solution : type_of% @OMA.S_mo_249475.main := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> decide
  · ext i j
    fin_cases i <;> fin_cases j <;> decide
  · intro h
    have he := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 1 1) h
    have hne : (1 : ℤ) ≠ -1 := by decide
    exact hne he
