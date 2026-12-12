import OMAStatements.S_mo_210278

/-! Whole problem `mo-210278`: exactly ten of the `7 × 39 = 273` pairs `(a, b)` satisfy
`2 (b - 19)² = (a - 3)⁶ - (a - 3)² + 2`.  A finite check. -/

theorem OMA.solution : type_of% @OMA.S_mo_210278.main := by
  decide