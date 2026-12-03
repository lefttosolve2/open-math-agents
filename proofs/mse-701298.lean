import OMAStatements.S_mse_701298
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_701298.main := by
  intro F _ Φ f
  first | exact MulEquiv.irreducible_iff Φ | exact MulEquiv.irreducible_iff (f := Φ) | exact MulEquiv.irreducible_iff (f := Φ.toMulEquiv)
