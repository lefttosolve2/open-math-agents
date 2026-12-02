import OMAStatements.S_mo_379877

theorem OMA.solution : type_of% @OMA.S_mo_379877.main := by
  intro p q hp hq
  refine ⟨-(p : ℤ), (q : ℤ), Or.inr ⟨p, hp, Or.inr rfl⟩, Or.inr ⟨q, hq, Or.inl rfl⟩,
    Int.natCast_ne_zero.mpr hq.ne_zero, ?_⟩
  have hq' : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  push_cast
  field_simp [hq']
  ring
