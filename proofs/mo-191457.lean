import OMAStatements.S_mo_191457
open OMA.S_mo_191457
theorem OMA.solution : type_of% @OMA.S_mo_191457.main :=
  ⟨by ring, by simp [Polynomial.coeff_one, Polynomial.coeff_X], fun q => by nlinarith [sq_nonneg (q - 1 / 2)]⟩
