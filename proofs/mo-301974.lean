import OMAStatements.S_mo_301974

theorem OMA.solution : type_of% @OMA.S_mo_301974.main := by
  refine ⟨fun x => Real.exp_pos _, fun x => ?_, ?_, fun x => hasDerivAt_const x (1 : ℝ)⟩
  · rw [Real.sin_add_two_pi]
  · have h1 : HasDerivAt (fun x : ℝ => -Real.sin x) (-Real.cos 0) 0 :=
      (Real.hasDerivAt_sin 0).neg
    have h2 : HasDerivAt (fun x : ℝ => Real.exp (-Real.sin x))
        (Real.exp (-Real.sin 0) * (-Real.cos 0)) 0 := h1.exp
    simpa using h2
