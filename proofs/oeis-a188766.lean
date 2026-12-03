import OMAStatements.S_oeis_a188766

namespace OMA.S_oeis_a188766_Proof

private theorem proof : ∀ n : ℕ,
    OMA.S_oeis_a188766.InSeq n ↔
      1 ≤ n ∧ OMA.S_oeis_a188766.goldbachCount n ≠ 0 ∧
        ¬ (OMA.S_oeis_a188766.goldbachCount n).Prime := by
  intro n
  unfold OMA.S_oeis_a188766.InSeq OMA.S_oeis_a188766.IsComposite
  constructor
  · rintro ⟨hn, h1 | ⟨hgt, hnp⟩⟩
    · refine ⟨hn, ?_, ?_⟩
      · omega
      · rw [h1]; exact Nat.not_prime_one
    · exact ⟨hn, by omega, hnp⟩
  · rintro ⟨hn, hne, hnp⟩
    refine ⟨hn, ?_⟩
    by_cases h1 : OMA.S_oeis_a188766.goldbachCount n = 1
    · exact Or.inl h1
    · exact Or.inr ⟨by omega, hnp⟩

end OMA.S_oeis_a188766_Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a188766.main :=
  OMA.S_oeis_a188766_Proof.proof
