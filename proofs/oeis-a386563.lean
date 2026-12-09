import OMAStatements.S_oeis_a386563

open OMA.S_oeis_a386563


theorem OMA.solution : type_of% @OMA.S_oeis_a386563.main := by
  intro n
  change [1, 1, 8, 9, 0, 4, 8, 8, 2, 7, 8, 9, 0, 7][(n - 1) % 14]! < 10
  set i := (n - 1) % 14 with hi_def
  have hi : i < 14 := by
    rw [hi_def]
    exact Nat.mod_lt _ (by norm_num)
  interval_cases i <;> simp
