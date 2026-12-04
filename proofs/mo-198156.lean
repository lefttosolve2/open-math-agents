import OMAStatements.S_mo_198156

-- Problem: mo-198156
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_198156.main := by
  refine ⟨?_, ?_⟩
  · rintro ⟨a, b⟩ ⟨c, d⟩ h
    simp only [Prod.mk.injEq, neg_inj] at h
    exact Prod.ext h.1 h.2
  · intro x y h
    refine ⟨by rw [neg_sq]; exact h, ?_⟩
    constructor
    · intro hy
      have y0 : y = 0 := by linarith
      rw [y0] at h
      have : x * x = 1 := by nlinarith
      exact ⟨mul_self_eq_one_iff.1 this, y0⟩
    · rintro ⟨_, hy⟩; rw [hy]; simp
