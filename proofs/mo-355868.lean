import OMAStatements.S_mo_355868

open OMA.S_mo_355868 in
theorem OMA.solution : type_of% @OMA.S_mo_355868.main := by
  refine ⟨⟨3, le_refl _⟩, ⟨4, by norm_num⟩, ?_, ?_, ?_⟩
  · show ∀ v : Fin 3, ∃ e₁ e₂ : Fin 3, e₁ ≠ e₂ ∧
      ∀ e : Fin 3, (v.val = e.val ∨ v.val = (e.val + 1) % 3) ↔ e = e₁ ∨ e = e₂
    decide
  · show ∀ v : Fin 4, ∃ e₁ e₂ : Fin 4, e₁ ≠ e₂ ∧
      ∀ e : Fin 4, (v.val = e.val ∨ v.val = (e.val + 1) % 4) ↔ e = e₁ ∨ e = e₂
    decide
  · rintro ⟨ve, ee, -⟩
    have := Fintype.card_congr ve
    simp at this
