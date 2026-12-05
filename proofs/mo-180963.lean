import OMAStatements.S_mo_180963

theorem OMA.solution : type_of% @OMA.S_mo_180963.main := by
  intro n
  have h := Nat.mod_lt n (by decide : 0 < 4)
  rw [Nat.add_mod, pow_two, Nat.mul_mod]
  interval_cases hq : n % 4 <;> simp_all <;> omega
