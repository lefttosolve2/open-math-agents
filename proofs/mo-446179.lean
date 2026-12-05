import OMAStatements.S_mo_446179

theorem OMA.solution : type_of% @OMA.S_mo_446179.main := by
  intro p q r s
  constructor
  · constructor
    · intro h
      have h0 := h 1 0 0 1
      have hq := congrArg Prod.fst h0
      have hp := congrArg Prod.snd h0
      simp only [mul_zero, mul_one, zero_mul, zero_add, sub_zero, add_zero] at hq hp
      constructor <;> linarith
    · rintro ⟨rfl,rfl⟩ a b c d
      apply Prod.ext <;> simp <;> ring
  · constructor
    · intro a b
      constructor
      · intro h
        have ha := h 0 1
        have hb := h 1 0
        constructor <;> linarith
      · rintro ⟨rfl,rfl⟩ c d
        ring
    · intro a b
      apply Prod.ext <;> simp <;> ring