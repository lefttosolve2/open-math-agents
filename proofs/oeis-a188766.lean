import OMAStatements.S_oeis_a188766

-- Problem: A188766: Numbers n such that the number of decompositions of 2n into sum of two primes (counting 1 as a prime) is 1 or a composite.
-- Upstream: formal-conjectures statements/oeis-a188766.lean:0 (declaration OMA.S_oeis_a188766.main)
-- Credit: @hafidh561 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_oeis_a188766.main := by
  intro n
  unfold OMA.S_oeis_a188766.InSeq OMA.S_oeis_a188766.IsComposite
  constructor
  · rintro ⟨h1, h | ⟨hlt, hnp⟩⟩
    · refine ⟨h1, ?_, ?_⟩
      · omega
      · rw [h]
        exact Nat.not_prime_one
    · exact ⟨h1, by omega, hnp⟩
  · rintro ⟨h1, hne, hnp⟩
    refine ⟨h1, ?_⟩
    by_cases hc : OMA.S_oeis_a188766.goldbachCount n = 1
    · exact Or.inl hc
    · exact Or.inr ⟨by omega, hnp⟩
