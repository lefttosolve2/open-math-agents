import OMAStatements.S_mo_357570
import Mathlib

/-!
Proof of mo-357570: the Gaussian integral `∫ exp (-x²) = √π`, the case `b = 1` of Mathlib's
`integral_gaussian` (`∫ exp (-b x²) = √(π / b)`).
-/

theorem OMA.solution : type_of% @OMA.S_mo_357570.main := by
  have h := integral_gaussian 1
  simp only [one_mul, div_one] at h
  convert h using 2 with x
  ring_nf
