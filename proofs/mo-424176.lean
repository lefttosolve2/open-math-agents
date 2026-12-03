import OMAStatements.S_mo_424176

theorem OMA.solution : type_of% @OMA.S_mo_424176.main := by
  intro c hc
  refine ⟨fun x => ?_, fun x => Real.sin_add_two_pi x⟩
  refine ⟨Real.hasDerivAt_sin x, Real.hasDerivAt_cos x, ?_, ?_⟩
  · have hsin : -1 ≤ Real.sin x := Real.neg_one_le_sin x
    exact mul_pos (by linarith) (Real.exp_pos _)
  · rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    ring
