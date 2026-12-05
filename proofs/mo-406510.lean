import OMAStatements.S_mo_406510

-- Problem: mo-406510
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_406510.main := by
  intro _ μ hμ
  have h : ∀ U : Matrix.unitaryGroup (Fin 1) ℂ,
      ‖Matrix.trace (U : Matrix (Fin 1) (Fin 1) ℂ)‖ = 1 := by
    intro U
    have h1 := Matrix.mem_unitaryGroup_iff'.1 U.2
    have h2 := congrFun (congrFun h1 0) 0
    simp only [Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_one, Fin.isValue,
      Matrix.one_apply_eq] at h2
    have h3 : ‖(U : Matrix (Fin 1) (Fin 1) ℂ) 0 0‖ * ‖(U : Matrix (Fin 1) (Fin 1) ℂ) 0 0‖ = 1 := by
      have := congrArg norm h2
      simpa using this
    have h4 : ‖(U : Matrix (Fin 1) (Fin 1) ℂ) 0 0‖ = 1 :=
      (mul_self_eq_one_iff.1 h3).resolve_right (by
        intro h
        linarith [norm_nonneg ((U : Matrix (Fin 1) (Fin 1) ℂ) 0 0)])
    simpa [Matrix.trace, Fin.sum_univ_one] using h4
  simp only [h]
  simp
