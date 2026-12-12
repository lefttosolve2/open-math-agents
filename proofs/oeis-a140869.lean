import OMAStatements.S_oeis_a140869

-- Shorter proof. Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a140869.lean (via LTS Wiki)
-- Builds on @midnitefox and the A144652 factorization.
-- Related argument: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a144652.lean
theorem OMA.solution : type_of% @OMA.S_oeis_a140869.main := fun h H =>
  ⟨by simp, fun p q e => by
    obtain ⟨⟨a,rfl⟩,b,rfl⟩ := Nat.odd_mul.1 (e ▸ ⟨2*h+2,by ring⟩ : Odd (p*q))
    simp
    by_contra!
    rcases le_total a b with l|l <;> exact H ⟨_,_,by omega,l,by unfold OMA.S_oeis_a140869.T; grind⟩⟩
