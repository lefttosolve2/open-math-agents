import OMAStatements.S_mo_79478

theorem OMA.solution : type_of% @OMA.S_mo_79478.main := fun Ω n β H q hq X U V hX c hc =>
  ⟨fun t ω => by rw [hX]; ring, fun t ω i => by field_simp, mul_pos (sq_pos_of_ne_zero hc) hq,
    fun hn he => hn (mul_right_cancel₀ hq.ne' (he.trans (one_mul q).symm))⟩
