import OMAStatements.S_mse_3142145

theorem OMA.solution : type_of% @OMA.S_mse_3142145.main := by
  refine ⟨Real.deriv_exp, ?_⟩
  rintro ⟨p, hp⟩
  have hd : p.derivative = p := Polynomial.funext fun x => by
    rw [← Polynomial.deriv p, show (fun t => p.eval t) = Real.exp from funext hp,
      Real.deriv_exp, hp x]
  have hn : p ≠ 0 := by
    rintro rfl
    simpa using hp 0
  simpa [hd] using Polynomial.degree_derivative_lt hn
