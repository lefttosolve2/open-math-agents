import OMAStatements.S_mo_431355

theorem OMA.solution : type_of% @OMA.S_mo_431355.main := by
  intro nodes ω hω f hf target
  set P : Polynomial ℂ := ∏ x ∈ nodes, (Polynomial.X - Polynomial.C (x : ℂ)) with hPdef
  have hP0 : ∀ x ∈ nodes, P.eval (x : ℂ) = 0 := by
    intro x hx
    rw [hPdef, Polynomial.eval_prod]
    exact Finset.prod_eq_zero hx (by simp)
  have hPI : P.eval (Complex.I * ω) ≠ 0 := by
    rw [hPdef, Polynomial.eval_prod, Finset.prod_ne_zero_iff]
    intro x _ h
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at h
    have h2 := congrArg Complex.im h
    simp at h2
    exact hω h2
  set c := (target - f (Complex.I * ω)) / P.eval (Complex.I * ω) with hc
  refine ⟨fun z => f z + c * P.eval z, ?_, ?_, ?_⟩
  · exact hf.add ((Polynomial.differentiable P).const_mul c)
  · intro x hx
    simp [hP0 x hx]
  · simp only [hc]
    field_simp
    ring
