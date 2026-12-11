import OMAStatements.S_mo_201554

open OMA.S_mo_201554

theorem OMA.solution : type_of% @OMA.S_mo_201554.main := fun n h => by
  obtain ⟨_, _⟩ := Finset.mem_Icc.1 h
  interval_cases n <;> simp [D, R, Z, Finset.sum_range_succ, Nat.descFactorial, Nat.choose, Nat.factorial] <;> ring
