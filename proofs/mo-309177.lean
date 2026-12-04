import OMAStatements.S_mo_309177

-- Problem: mo-309177
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_309177.main := by
  intro x
  split_ifs with h
  · ext z; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_le]; nlinarith [sq_nonneg z]
  · push_neg at h
    ext z
    simp only [Set.mem_setOf_eq, Set.mem_Icc]
    constructor
    · intro hz
      exact abs_le.1 (Real.abs_le_sqrt (by linarith))
    · intro hz
      have h1 : |z| ≤ Real.sqrt (x+1) := abs_le.2 hz
      have h2 : |z|^2 ≤ Real.sqrt (x+1)^2 := pow_le_pow_left₀ (abs_nonneg z) h1 2
      rw [sq_abs, Real.sq_sqrt (by linarith)] at h2
      linarith
