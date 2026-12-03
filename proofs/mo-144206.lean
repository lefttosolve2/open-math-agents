import OMAStatements.S_mo_144206

theorem OMA.solution : type_of% @OMA.S_mo_144206.main := by
  have hfst : ∀ x : OMA.S_mo_144206.A, (OMA.S_mo_144206.eps * x).fst = 0 := by
    intro x; simp [OMA.S_mo_144206.eps]
  have hsnd : ∀ x : OMA.S_mo_144206.A, (OMA.S_mo_144206.eps * x).snd = x.fst := by
    intro x; simp [OMA.S_mo_144206.eps]
  refine ⟨?_, ?_, fun x => ?_, fun x hx h => ?_⟩
  · intro h
    have := congrArg TrivSqZeroExt.snd h
    simp [OMA.S_mo_144206.eps] at this
  · ext <;> simp [hfst, hsnd, OMA.S_mo_144206.eps]
  · constructor
    · intro h
      refine ⟨TrivSqZeroExt.inl x.snd, ?_⟩
      have h1 : x.fst = 0 := by rw [← hsnd x, h]; rfl
      ext
      · simp [hfst, h1]
      · simp [hsnd]
    · rintro ⟨y, rfl⟩
      ext
      · simp [hfst]
      · rw [hsnd, hfst]; rfl
  · have := congrArg TrivSqZeroExt.snd h
    rw [hsnd, hx] at this
    simp at this
