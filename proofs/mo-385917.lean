import OMAStatements.S_mo_385917

open MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_385917.main := by
  refine ⟨?_, ?_, ?_⟩
  · simp [OMA.S_mo_385917.F]
  · simp [OMA.S_mo_385917.F, Derivation.leibniz, Derivation.leibniz_pow, pderiv_X]
  · simp [OMA.S_mo_385917.F, Derivation.leibniz, Derivation.leibniz_pow, pderiv_X]
