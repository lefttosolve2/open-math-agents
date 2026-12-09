import OMAStatements.S_mo_379877

open OMA.S_mo_379877

theorem OMA.solution : type_of% @OMA.S_mo_379877.main := by
  intro p q hp hq
  refine ⟨-(p : ℤ), (q : ℤ), ?_, ?_, ?_, ?_⟩
  · exact Or.inr ⟨p, hp, Or.inr rfl⟩
  · exact Or.inr ⟨q, hq, Or.inl rfl⟩
  · exact_mod_cast hq.ne_zero
  · have hq0 : (q : ℂ) ≠ 0 := by
      exact_mod_cast hq.ne_zero
    push_cast
    field_simp [hq0] <;> ring
