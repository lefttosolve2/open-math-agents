import OMAStatements.S_mo_457464

theorem OMA.solution : type_of% @OMA.S_mo_457464.main := fun x y z B hB h => by
  simp [show x * (y + B * z) = x * y + B * (x * z) by ring, Nat.mod_eq_of_lt h, Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt h]
