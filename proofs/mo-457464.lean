import OMAStatements.S_mo_457464

theorem OMA.solution : type_of% @OMA.S_mo_457464.main := by
  intro x y z B hB hxy
  have hpack : x * (y + B * z) = x * y + B * (x * z) := by ring
  rw [hpack]
  constructor
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hxy]
  · rw [Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt hxy, zero_add]
