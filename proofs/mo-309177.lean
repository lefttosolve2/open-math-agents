import OMAStatements.S_mo_309177

theorem OMA.solution : type_of% @OMA.S_mo_309177.main := by
  intro x
  ext z
  by_cases hx : x < -1
  · rw [if_pos hx]
    change (z ^ 2 - 1 ≤ x) ↔ False
    constructor
    · intro hz
      linarith [sq_nonneg z]
    · exact False.elim
  · rw [if_neg hx]
    change (z ^ 2 - 1 ≤ x) ↔
      -Real.sqrt (x + 1) ≤ z ∧ z ≤ Real.sqrt (x + 1)
    have hx' : 0 ≤ x + 1 := by linarith
    rw [sub_le_iff_le_add]
    exact Real.sq_le hx'
