import OMAStatements.S_mo_476684

/-!
# Proof of MathOverflow 476684

By the Weierstrass approximation theorem (`polynomialFunctions_closure_eq_top`), the polynomial
functions are dense in `C(Set.Icc a b, ℝ)` for every `a b : ℝ`.
-/

-- Credit: @Oceanswave

theorem OMA.solution : type_of% @OMA.S_mo_476684.main :=
  polynomialFunctions_closure_eq_top
