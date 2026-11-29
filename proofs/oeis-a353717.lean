import OMAStatements.S_oeis_a353717

open OMA.S_oeis_a353717

theorem OMA.solution : type_of% @OMA.S_oeis_a353717.main := by
  classical
  intro a _ h
  constructor
  · intro n
    unfold index
    split_ifs with hmem
    · exact congrArg (fun x : ℕ => (x : ℤ)) (h.injective (Nat.find_spec hmem))
    · exact (hmem ⟨n, rfl⟩).elim
  · intro n
    unfold index
    split_ifs with hmem
    · simpa using Nat.find_spec hmem
    · exact (hmem (h.surjective n)).elim
