import OMAStatements.S_oeis_a144652

-- Shorter proof. Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a144652.lean (via LTS Wiki)
theorem OMA.solution : type_of% @OMA.S_oeis_a144652.main := fun h hh H =>
  ⟨by simp; omega, fun p q e => by
    obtain ⟨⟨a,rfl⟩,b,rfl⟩ := Nat.odd_mul.1 (e ▸ ⟨2*h,by ring⟩ : Odd (p*q))
    simp
    by_contra!
    obtain l|l := le_total a b <;> exact H ⟨_,_,by omega,l,by show _/2=_; grind⟩⟩
