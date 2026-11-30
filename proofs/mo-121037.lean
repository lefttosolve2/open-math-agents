import OMAStatements.S_mo_121037

open scoped Pointwise

theorem OMA.solution : type_of% @OMA.S_mo_121037.main := by
  intro n hn
  ext z
  simp only [Finset.mem_sub, Finset.mem_Icc]
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    omega
  · intro hz
    by_cases h : 0 ≤ z
    · exact ⟨z + 1, by omega, 1, by omega, by omega⟩
    · exact ⟨1, by omega, 1 - z, by omega, by omega⟩
