import OMAStatements.S_mo_208743
import Mathlib

/-!
# MO 208743: `∫₀^∞ e^{-x²} dx = √π / 2`

This is Mathlib's `integral_gaussian_Ioi` at `b = 1`.
-/

namespace OMA.P208743

open Set

theorem main' : (∫ x in Ioi (0:ℝ), Real.exp (-(x^2))) = Real.sqrt Real.pi / 2 := by
  have h := integral_gaussian_Ioi 1
  simpa [neg_one_mul, div_one] using h

end OMA.P208743

theorem OMA.solution : type_of% @OMA.S_mo_208743.main := OMA.P208743.main'
