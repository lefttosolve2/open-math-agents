import OMAStatements.S_mo_375068

open OMA.S_mo_375068


theorem OMA.solution : type_of% @OMA.S_mo_375068.main := by
  intro C X X' _ _ hX hX'
  have h₁ : Nonempty ((X × X') ≃ₜ X) := hX.2 X' inferInstance hX'.1
  have h₂ : Nonempty ((X' × X) ≃ₜ X') := hX'.2 X inferInstance hX.1
  obtain ⟨e₁⟩ := h₁
  obtain ⟨e₂⟩ := h₂
  exact ⟨e₁.symm.trans ((Homeomorph.prodComm X X').trans e₂)⟩
