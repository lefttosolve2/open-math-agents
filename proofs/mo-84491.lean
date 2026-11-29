import OMAStatements.S_mo_84491

theorem OMA.solution : type_of% @OMA.S_mo_84491.main := by
  refine ⟨?_, by decide⟩
  have h2 : (2 : MvPolynomial (Fin 3) (ZMod 2)) = 0 := by
    have := CharP.cast_eq_zero (MvPolynomial (Fin 3) (ZMod 2)) 2
    simpa using this
  linear_combination (MvPolynomial.X 0 : MvPolynomial (Fin 3) (ZMod 2)) * h2
