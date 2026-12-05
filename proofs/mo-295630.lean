import OMAStatements.S_mo_295630

theorem OMA.solution : type_of% @OMA.S_mo_295630.main := by
  refine ⟨by intro z; rfl, ?_, ?_⟩
  · intro h
    letI : Module.Flat ℤ (ℤ × ZMod 2) := h
    have hz : (2 : ℤ) • ((0, 1) : ℤ × ZMod 2) = 0 := by
      apply Prod.ext
      · norm_num
      · change (2 : ZMod 2) = 0
        decide
    have hn : ((0, 1) : ℤ × ZMod 2) ≠ 0 := by decide
    exact hn ((smul_eq_zero.mp hz).resolve_left (by norm_num))
  · intro R inst x y hx hx2 hy hy2
    constructor
    · linear_combination hx + hy
    constructor
    · linear_combination hx2 + hy2 + y * hx
    · constructor
      · linear_combination -hx
      · linear_combination hx2 + hx