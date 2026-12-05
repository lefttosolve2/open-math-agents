import OMAStatements.S_mo_309177

theorem OMA.solution : type_of% @OMA.S_mo_309177.main := by
  intro x
  split_ifs with h
  · ext z
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    nlinarith [sq_nonneg z]
  · have hnon : 0 ≤ x + 1 := by linarith
    ext z
    rw [Set.mem_setOf_eq, Set.mem_Icc, ← abs_le, ← sq_le_sq₀ (abs_nonneg z) (Real.sqrt_nonneg _),
      sq_abs, Real.sq_sqrt hnon]
    constructor <;> intro hle <;> linarith
