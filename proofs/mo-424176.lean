import OMAStatements.S_mo_424176

theorem OMA.solution : type_of% @OMA.S_mo_424176.main := by
  intro c hc
  constructor
  · intro x
    refine ⟨Real.hasDerivAt_sin x, Real.hasDerivAt_cos x, ?_, ?_⟩
    · exact mul_pos (by linarith [Real.neg_one_le_sin x]) (Real.exp_pos _)
    · have hexp : Real.exp (-Real.sin x) * Real.exp (Real.sin x) = 1 := by
        rw [← Real.exp_add]
        simp
      calc
        -Real.sin x = c - (c + Real.sin x) := by ring
        _ = c - ((c + Real.sin x) * Real.exp (-Real.sin x)) * Real.exp (Real.sin x) := by
          rw [mul_assoc, hexp, mul_one]
  · intro x
    exact Real.sin_add_two_pi x