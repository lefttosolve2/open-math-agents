import OMAStatements.S_oeis_a386563

/-! Solution of `OMA.S_oeis_a386563.main`: every listed digit is below ten. -/

theorem OMA.solution : type_of% @OMA.S_oeis_a386563.main := by
  intro n
  show ([1, 1, 8, 9, 0, 4, 8, 8, 2, 7, 8, 9, 0, 7] : List ℕ)[(n - 1) % 14]! < 10
  set k := (n - 1) % 14 with hk
  have hklt : k < 14 := Nat.mod_lt _ (by norm_num)
  interval_cases k <;> simp
