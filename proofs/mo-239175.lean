-- Credit: @longvvy
import OMAStatements.S_mo_239175

theorem OMA.solution : type_of% @OMA.S_mo_239175.main := by
  refine ⟨by ring, by ring, by ring, ?_⟩
  intro h
  have := congrArg (fun p => Polynomial.coeff p 4) h
  simp [Polynomial.coeff_X_pow, Polynomial.coeff_one, Polynomial.coeff_X] at this
