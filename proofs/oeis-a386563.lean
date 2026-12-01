import OMAStatements.S_oeis_a386563

theorem OMA.solution : type_of% @OMA.S_oeis_a386563.main := by
  intro n
  unfold OMA.S_oeis_a386563.a
  set r := (n - 1) % 14
  have hr : r < 14 := by
    exact Nat.mod_lt _ (by norm_num)
  interval_cases r <;> norm_num
