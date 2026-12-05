import OMAStatements.S_mo_216166

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_216166.main := by
  dsimp only
  simp [derivative_pow, Polynomial.C_ofNat]
  <;> ring
