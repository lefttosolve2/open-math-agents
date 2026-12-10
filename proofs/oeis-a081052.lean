import OMAStatements.S_oeis_a081052

open OMA.S_oeis_a081052 in

theorem OMA.solution : type_of% @OMA.S_oeis_a081052.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  simp [a, s, Nat.stirlingFirst_succ_succ]
  ring
