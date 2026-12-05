import OMAStatements.S_mo_275590

theorem OMA.solution : type_of% @OMA.S_mo_275590.main := by
  refine ⟨by fun_prop, ?_, ?_⟩
  · intro x y
    constructor
    · simpa [Pi.pow_def, id_def] using (((hasDerivAt_id x).pow 2).add_const (y^2))
    · simpa [Pi.pow_def, id_def] using (((hasDerivAt_id y).pow 2).const_add (x^2))
  · intro x y r hr he
    by_contra! hn
    obtain ⟨hx, hy⟩ := hn
    have : x = 0 := by linarith
    have : y = 0 := by linarith
    nlinarith [sq_pos_of_pos hr]
