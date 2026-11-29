import OMAStatements.S_mo_87290

theorem OMA.solution : type_of% @OMA.S_mo_87290.main := by
  refine ⟨?_, ?_⟩
  · intro R _ a b₁ b₂ f₁ g₁ f₂ g₂ h₁ h₂
    linear_combination (f₂ * a + g₂ * b₂) * h₁ + h₂
  · intro R _ a b₁ b₂ l hq ⟨f₁, g₁, h₁⟩ ⟨f₂, g₂, h₂⟩
    refine ⟨f₂ + g₂ * f₁ * l * b₂, g₂ * g₁, ?_⟩
    have e : l * b₂ * a = a * b₂ := hq.symm
    calc (f₂ + g₂ * f₁ * l * b₂) * a + g₂ * g₁ * (b₁ * b₂)
        = f₂ * a + g₂ * f₁ * (l * b₂ * a) + g₂ * g₁ * (b₁ * b₂) := by noncomm_ring
      _ = f₂ * a + g₂ * f₁ * (a * b₂) + g₂ * g₁ * (b₁ * b₂) := by rw [e]
      _ = f₂ * a + g₂ * ((f₁ * a + g₁ * b₁) * b₂) := by noncomm_ring
      _ = 1 := by rw [h₁, one_mul, h₂]
