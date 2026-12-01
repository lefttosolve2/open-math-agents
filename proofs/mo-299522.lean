import OMAStatements.S_mo_299522

theorem OMA.solution : type_of% @OMA.S_mo_299522.main := by
  intro E hd hs
  have hE : E = fun i j => if i = j then false else
      if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then E 0 1 else
      if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then E 0 2 else E 1 2 := by
    funext i j
    fin_cases i <;> fin_cases j <;> simp [hd, hs 1 0, hs 2 0, hs 2 1]
  rw [hE]
  generalize E 0 1 = a
  generalize E 0 2 = b
  generalize E 1 2 = c
  revert a b c
  decide
