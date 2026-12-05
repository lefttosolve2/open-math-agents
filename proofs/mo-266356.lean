import OMAStatements.S_mo_266356

theorem OMA.solution : type_of% @OMA.S_mo_266356.main := by
  intro V E inc color h
  refine ⟨fun v => h v 0, fun v => ?_⟩
  rcases h v 1 with ⟨e₁, h₁, u₁⟩
  rcases h v 2 with ⟨e₂, h₂, u₂⟩
  have hne : e₁ ≠ e₂ := by
    intro he
    rw [he] at h₁
    exact (by decide : (1 : Fin 3) ≠ 2) (h₁.2.symm.trans h₂.2)
  refine ⟨e₁, e₂, hne, h₁.1, h₂.1, fun e => ⟨?_, ?_⟩⟩
  · rintro ⟨hi, hc⟩
    have ht : ∀ c : Fin 3, c ≠ 0 → c = 1 ∨ c = 2 := by decide
    rcases ht (color e) hc with h | h
    · exact Or.inl (u₁ e ⟨hi, h⟩)
    · exact Or.inr (u₂ e ⟨hi, h⟩)
  · rintro (rfl | rfl)
    · exact ⟨h₁.1, by rw [h₁.2]; decide⟩
    · exact ⟨h₂.1, by rw [h₂.2]; decide⟩
