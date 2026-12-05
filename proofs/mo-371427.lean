import OMAStatements.S_mo_371427
import Mathlib

/-! A derivation of the polynomial ring in countably many variables is determined by its values on
the variables (`MvPolynomial.derivation_ext`), and any family of values is taken
(`MvPolynomial.mkDerivation`). -/

theorem OMA.solution : type_of% @OMA.S_mo_371427.main := by
  constructor
  · intro D₁ D₂ h
    exact MvPolynomial.derivation_ext fun i => congrFun h i
  · intro f
    refine ⟨MvPolynomial.mkDerivation ℚ f, ?_⟩
    funext k
    exact MvPolynomial.mkDerivation_X ℚ f k
