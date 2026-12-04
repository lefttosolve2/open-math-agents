import OMAStatements.S_oeis_a188766

open OMA.S_oeis_a188766

theorem OMA.solution : type_of% @OMA.S_oeis_a188766.main := by
  intro n
  unfold InSeq IsComposite
  constructor
  · rintro ⟨h1, h | ⟨h2, h3⟩⟩
    · refine ⟨h1, ?_, ?_⟩
      · omega
      · rw [h]
        exact Nat.not_prime_one
    · exact ⟨h1, by omega, h3⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, ?_⟩
    rcases Nat.lt_or_ge 1 (goldbachCount n) with h | h
    · exact Or.inr ⟨h, h3⟩
    · left
      omega
