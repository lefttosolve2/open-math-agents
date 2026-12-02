import OMAStatements.S_mo_449316

theorem OMA.solution : type_of% @OMA.S_mo_449316.main := by
  intro G _ H f
  constructor
  · intro h
    refine ⟨fun g => f g * g⁻¹, ?_, ?_⟩
    · intro g k hk
      dsimp only
      rw [h g k hk, mul_inv_rev, ← mul_assoc, mul_assoc (f g), mul_inv_cancel, mul_one]
    · intro g
      simp
  · rintro ⟨F, hF, hf⟩ g k hk
    rw [hf (g * k), hf g, hF g k hk, mul_assoc]
