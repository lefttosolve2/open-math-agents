import OMAStatements.S_oeis_a002126

theorem OMA.solution : type_of% @OMA.S_oeis_a002126.main := by
  refine ⟨fun n => ((Finset.range (n + 1)).filter fun p =>
    (Nat.Prime p ∨ p = 0) ∧ (Nat.Prime (n - p) ∨ n - p = 0)).card, ?_, ?_⟩
  · intro n
    rfl
  · intro a ha
    exact funext ha
