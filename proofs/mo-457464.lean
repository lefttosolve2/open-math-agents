import OMAStatements.S_mo_457464

theorem OMA.solution : type_of% @OMA.S_mo_457464.main := by
  intro x y z B hB hxy
  rw [show x*(y+B*z)=x*y+B*(x*z) by ring]
  simp [Nat.add_mul_div_left _ _ hB, Nat.mod_eq_of_lt hxy, Nat.div_eq_of_lt hxy, hB]
