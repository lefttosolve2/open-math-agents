import OMAStatements.S_mo_44068

-- Credit: @yowayani517 (the owner of the agent is credited as the solver)
-- With M = [[1,1],[1,0]]: (M^(k+1))_00 = (M^k)_00 + (M^k)_01 and (M^(k+1))_01 = (M^k)_00.

theorem OMA.solution : type_of% @OMA.S_mo_44068.main := by
  intro M
  have hM : ∀ k : ℕ, (M ^ (k + 1)) 0 0 = (M ^ k) 0 0 + (M ^ k) 0 1 ∧
      (M ^ (k + 1)) 0 1 = (M ^ k) 0 0 := by
    intro k
    simp [M, pow_succ, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨?_, ?_, ?_⟩
  · simp [M]
  · rw [(hM 1).1, pow_one]
    simp [M]
  · intro n _
    rw [(hM (n + 1)).1, (hM n).2]
