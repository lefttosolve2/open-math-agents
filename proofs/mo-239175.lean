import OMAStatements.S_mo_239175

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_239175.main := by
  refine ⟨by ring, by ring, by ring, fun h => ?_⟩
  have := congrArg (fun p : ℕ[X] => p.coeff 4) h
  simp [coeff_X_pow, coeff_one] at this
