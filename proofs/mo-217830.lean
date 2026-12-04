import OMAStatements.S_mo_217830

-- Problem: Possible Betti numbers of smooth complex varieties
-- Upstream: formal-conjectures statements/mo-217830.lean:0 (declaration OMA.S_mo_217830.main)
-- Credit: @AgenticEdge-CA (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_217830.main := by
  intro k A h
  have hOdd : Odd (2 * k + 1) := ⟨k, rfl⟩
  apply CharZero.eq_neg_self_iff.mp
  calc
    A.det = A.transpose.det := (Matrix.det_transpose A).symm
    _ = (-A).det := congrArg Matrix.det h
    _ = -A.det := by
      rw [Matrix.det_neg, Fintype.card_fin, hOdd.neg_pow (1 : ℝ), one_pow, neg_one_mul]
