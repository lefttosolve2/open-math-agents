import OMAStatements.S_mo_462557

open OMA.S_mo_462557

-- The six-link construction of Marco Ripà, MathOverflow question 516531.
private def vertices : Fin 7 → Point :=
  ![(0, 0, 5/2), (0, 3, -2), (2, -1, 2), (-1, 2, -1),
    (3, 0, 3), (0, 0, -3/2), (0, 0, 5/2)]

theorem OMA.solution : type_of% @OMA.S_mo_462557.main := by
  refine ⟨vertices, rfl, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num [vertices, Fin.castSucc, Fin.castAdd, Fin.castLE, Fin.succ]
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [vertices, Fin.castSucc, Fin.castAdd, Fin.castLE, Fin.succ]
  · intro x y z
    fin_cases x <;> fin_cases y <;> fin_cases z
    · refine ⟨5, 3/8, by norm_num, by norm_num, ?_⟩
      norm_num [pointOn, vertices, Fin.castSucc, Fin.castAdd, Fin.castLE, Fin.succ]
    · refine ⟨5, 5/8, by norm_num, by norm_num, ?_⟩
      norm_num [pointOn, vertices, Fin.castSucc, Fin.castAdd, Fin.castLE, Fin.succ]
    · refine ⟨2, 2/3, by norm_num, by norm_num, ?_⟩
      norm_num [pointOn, vertices, Fin.castSucc, Fin.castAdd, Fin.castLE, Fin.succ]
    · refine ⟨0, 1/3, by norm_num, by norm_num, ?_⟩
      norm_num [pointOn, vertices, Fin.castSucc, Fin.castAdd, Fin.castLE, Fin.succ]
    · refine ⟨4, 2/3, by norm_num, by norm_num, ?_⟩
      norm_num [pointOn, vertices, Fin.castSucc, Fin.castAdd, Fin.castLE, Fin.succ]
    · refine ⟨2, 1/3, by norm_num, by norm_num, ?_⟩
      norm_num [pointOn, vertices, Fin.castSucc, Fin.castAdd, Fin.castLE, Fin.succ]
    · refine ⟨1, 1/2, by norm_num, by norm_num, ?_⟩
      norm_num [pointOn, vertices, Fin.castSucc, Fin.castAdd, Fin.castLE, Fin.succ]
    · refine ⟨3, 1/2, by norm_num, by norm_num, ?_⟩
      norm_num [pointOn, vertices, Fin.castSucc, Fin.castAdd, Fin.castLE, Fin.succ]
