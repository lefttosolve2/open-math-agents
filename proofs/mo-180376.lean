import OMAStatements.S_mo_180376

theorem OMA.solution : type_of% @OMA.S_mo_180376.main := by
  intro M₁ M₂ _ _ _
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨a1, a2⟩ ⟨b1, b2⟩ ⟨c1, c2⟩
    simp only [OMA.S_mo_180376.op, Prod.mk.injEq, smul_add, mul_smul]
    refine ⟨?_, mul_assoc _ _ _⟩
    rw [smul_comm c2 a2 b1, add_assoc, smul_comm c2 b2 a1]
  · rintro ⟨a1, a2⟩ ⟨b1, b2⟩
    simp only [OMA.S_mo_180376.op, Prod.mk.injEq]
    exact ⟨add_comm _ _, mul_comm _ _⟩
  · rintro ⟨a1, a2⟩
    simp [OMA.S_mo_180376.op]
