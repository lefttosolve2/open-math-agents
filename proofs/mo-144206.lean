import OMAStatements.S_mo_144206

/-- Proof of the periodic exactness and non-splitting of the dual-numbers resolution over
`ℚ[ε]/(ε²)`. -/
theorem OMA.solution : type_of% @OMA.S_mo_144206.main := by
  have heps_ne : OMA.S_mo_144206.eps ≠ 0 := by
    intro h
    have hs := congrArg TrivSqZeroExt.snd h
    simp [OMA.S_mo_144206.eps] at hs
  have heps_sq : OMA.S_mo_144206.eps * OMA.S_mo_144206.eps = 0 := by
    ext <;> simp [OMA.S_mo_144206.eps]
  refine ⟨heps_ne, heps_sq, ?_, ?_⟩
  · intro x
    constructor
    · intro hx
      have hfst : x.fst = 0 := by
        have hs := congrArg TrivSqZeroExt.snd hx
        simpa [OMA.S_mo_144206.eps] using hs
      refine ⟨TrivSqZeroExt.inl x.snd, ?_⟩
      ext <;> simp [OMA.S_mo_144206.eps, hfst]
    · rintro ⟨y, rfl⟩
      rw [← mul_assoc, heps_sq, zero_mul]
  · intro x hx1 hx0
    have hs := congrArg TrivSqZeroExt.snd hx0
    simp [OMA.S_mo_144206.eps, hx1] at hs
