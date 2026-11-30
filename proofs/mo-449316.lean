import OMAStatements.S_mo_449316

theorem OMA.solution : type_of% @OMA.S_mo_449316.main := by
  intro G _ H f
  constructor
  · intro hf
    refine ⟨fun g => f g * g⁻¹, fun g h hh => ?_, fun g => by simp⟩
    show f (g * h) * (g * h)⁻¹ = f g * g⁻¹
    rw [hf g h hh]
    group
  · rintro ⟨F, hF, hfF⟩ g h hh
    rw [hfF, hfF, hF g h hh, mul_assoc]
