import OMAStatements.S_mo_353150

/-!
# Proof of MathOverflow 353150 (degree-three cancellation-free Schur expansions)

We evaluate the nine finite border-strip tableau counts for the degree-three diagrams
`row`, `hook`, and `column` by decidable finite computation, and verify each polynomial
identity against `schur3`, `schur21`, and `x * y * z` via `ring`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_353150.main := by
  intro x y z
  have hr3 : OMA.S_mo_353150.tableaux [3] OMA.S_mo_353150.row = 1 := by decide
  have hr12 : OMA.S_mo_353150.tableaux [1, 2] OMA.S_mo_353150.row = 1 := by decide
  have hr111 : OMA.S_mo_353150.tableaux [1, 1, 1] OMA.S_mo_353150.row = 1 := by decide
  have hh3 : OMA.S_mo_353150.tableaux [3] OMA.S_mo_353150.hook = 1 := by decide
  have hh12 : OMA.S_mo_353150.tableaux [1, 2] OMA.S_mo_353150.hook = 2 := by decide
  have hh111 : OMA.S_mo_353150.tableaux [1, 1, 1] OMA.S_mo_353150.hook = 2 := by decide
  have hc3 : OMA.S_mo_353150.tableaux [3] OMA.S_mo_353150.column = 1 := by decide
  have hc12 : OMA.S_mo_353150.tableaux [1, 2] OMA.S_mo_353150.column = 1 := by decide
  have hc111 : OMA.S_mo_353150.tableaux [1, 1, 1] OMA.S_mo_353150.column = 1 := by decide
  refine ⟨?_, ?_, ?_⟩
  · simp only [OMA.S_mo_353150.expand, OMA.S_mo_353150.schur3, OMA.S_mo_353150.schur21,
      hr3, hr12, hr111]
    norm_num
    ring
  · simp only [OMA.S_mo_353150.expand, OMA.S_mo_353150.schur3, OMA.S_mo_353150.schur21,
      hh3, hh12, hh111]
    norm_num
    ring
  · simp only [OMA.S_mo_353150.expand, OMA.S_mo_353150.schur3, OMA.S_mo_353150.schur21,
      hc3, hc12, hc111]
    norm_num
    ring
