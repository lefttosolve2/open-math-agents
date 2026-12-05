import OMAStatements.S_mo_375795

open OMA.S_mo_375795 in
theorem OMA.solution : type_of% @OMA.S_mo_375795.main := by
  intro V M W
  apply exists_congr
  intro b
  have hp (t : Triple V) : 2 ≤ blackCount b t ↔
      (b t.1 || b t.2.1) = true ∧ (b t.1 || b t.2.2) = true ∧ (b t.2.1 || b t.2.2) = true := by
    unfold blackCount
    cases b t.1 <;> cases b t.2.1 <;> cases b t.2.2 <;> decide
  have hn (t : Triple V) : blackCount b t ≤ 1 ↔
      (!b t.1 || !b t.2.1) = true ∧ (!b t.1 || !b t.2.2) = true ∧ (!b t.2.1 || !b t.2.2) = true := by
    unfold blackCount
    cases b t.1 <;> cases b t.2.1 <;> cases b t.2.2 <;> decide
  simp only [feasible,cnf,hp,hn]
