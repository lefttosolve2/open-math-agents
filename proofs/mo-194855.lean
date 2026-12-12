import OMAStatements.S_mo_194855

/-! Whole problem `mo-194855`: in the symmetric group on three letters every element satisfies
`x * x * (r⁻¹ * x * r) * (r⁻¹ * x * r) = 1` for the transposition `r = (1 2)`, a finite check
over the six permutations. -/

theorem OMA.solution : type_of% @OMA.S_mo_194855.main := by
  decide