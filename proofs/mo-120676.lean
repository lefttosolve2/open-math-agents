import OMAStatements.S_mo_120676

theorem OMA.solution : type_of% @OMA.S_mo_120676.main := by
  intro d p A ε hd hε hp hA
  calc
    (4 * ε / Real.pi) * A = ε * (4 / Real.pi * A) := by ring
    _ ≤ ε * d ^ 2 := mul_le_mul_of_nonneg_left hA hε
    _ = d * (ε * d) := by ring
    _ ≤ d * (p - (2 - ε) * d) :=
      mul_le_mul_of_nonneg_left (by nlinarith only [hp]) hd
