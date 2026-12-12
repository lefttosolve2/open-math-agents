import OMAStatements.S_mo_230490

open OMA.S_mo_230490


theorem OMA.solution : type_of% @OMA.S_mo_230490.main := by
  intro K _ a x y ha
  constructor
  · intro h
    constructor
    · intro hx
      rw [hx, zero_mul] at h
      exact ha h.symm
    · rw [eq_div_iff_mul_eq]
      · simpa [mul_comm] using h
      · intro hx
        rw [hx, zero_mul] at h
        exact ha h.symm
  · rintro ⟨hx, rfl⟩
    field_simp [hx]
