import OMAStatements.S_mo_235975

theorem OMA.solution : type_of% @OMA.S_mo_235975.main := by
  intro a b
  constructor
  · constructor
    · rintro ⟨ha, hb, hab⟩
      refine ⟨ha, div_ne_zero hb ha, ?_⟩
      intro h
      have : b = a := (div_eq_one_iff_eq ha).mp h
      exact hab this.symm
    · rintro ⟨ha, hb, hab⟩
      refine ⟨ha, ?_, ?_⟩
      · intro h
        apply hb
        simp [h]
      · intro h
        apply hab
        rw [← h]
        exact div_self ha
  · intro ha
    field_simp