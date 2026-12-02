import OMAStatements.S_mo_103442

theorem OMA.solution : type_of% @OMA.S_mo_103442.main := by
  intro n hn
  constructor
  · simp
  · have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    rw [Nat.cast_sub (by omega)]
    field_simp
    ring