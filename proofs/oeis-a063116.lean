import OMAStatements.S_oeis_a063116

open OMA.S_oeis_a063116 in
theorem OMA.solution : type_of% @OMA.S_oeis_a063116.main := fun n hn => by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  simp [a, A, B, Nat.factorial_succ, Finset.sum_range_succ, pow_succ]
  grind
