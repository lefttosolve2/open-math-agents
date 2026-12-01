import OMAStatements.S_mo_429496

theorem OMA.solution : type_of% @OMA.S_mo_429496.main := by
  intro x
  constructor
  · intro h
    have h0 := h 0
    rw [abs_zero, zero_add, zero_sub, abs_neg, abs_one] at h0
    constructor
    · rcases abs_cases x with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;>
        rcases abs_cases (x - 1) with ⟨h2, h2'⟩ | ⟨h2, h2'⟩ <;> linarith
    · rcases abs_cases x with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;>
        rcases abs_cases (x - 1) with ⟨h2, h2'⟩ | ⟨h2, h2'⟩ <;> linarith
  · rintro ⟨h1, h2⟩ z
    rw [abs_of_nonneg h1, abs_of_nonpos (by linarith : x - 1 ≤ 0)]
    rcases abs_cases z with ⟨h3, h3'⟩ | ⟨h3, h3'⟩ <;>
      rcases abs_cases (z - 1) with ⟨h4, h4'⟩ | ⟨h4, h4'⟩ <;> linarith
