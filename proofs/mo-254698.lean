import OMAStatements.S_mo_254698

open OMA.S_mo_254698


theorem OMA.solution : type_of% @OMA.S_mo_254698.main := by
  constructor
  · rintro ⟨x, y, z⟩ h
    simp only [V, Set.mem_ofPred_eq] at h ⊢
    constructor
    · simp [g1]
      ring_nf at h ⊢
      exact h
    · simp [g2]
      ring_nf at h ⊢
      exact h
  · rintro ⟨x, y, z⟩
    simp [g1]
