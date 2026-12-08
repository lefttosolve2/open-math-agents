import OMAStatements.S_mo_425858

/-! Choosing z = y + 1 leaves 2y = x² + 1. Each odd x gives a solution. -/
theorem OMA.solution : type_of% @OMA.S_mo_425858.main := by
  constructor
  · apply Set.infinite_of_injective_forall_mem (f := fun t : ℤ =>
      let y := 2*t*(t+1)+1
      (2*t+1, y, y+1))
    · intro a b h
      have := congrArg Prod.fst h
      dsimp at this
      omega
    · intro t
      show _ = _
      ring
  · rintro ⟨x, y, z, hx, hy, hz, he⟩
    nlinarith [mul_pos hx hy]
