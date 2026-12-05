import OMAStatements.S_mo_31560

theorem OMA.solution : type_of% @OMA.S_mo_31560.main := by
  intro K _ A ⟨a, ha⟩ hn
  have he : {z : K | ∃ a ∈ A, a*z = 0} = {0} := by
    ext z
    constructor
    · rintro ⟨b, hb, hz⟩
      exact (mul_eq_zero.mp hz).resolve_left (hn _ hb)
    · intro hz
      exact ⟨a, ha, by rw [show z = 0 from hz, mul_zero]⟩
  exact ⟨he, by rw [he]; rfl⟩
