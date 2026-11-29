import OMAStatements.S_mo_84491
import Mathlib

namespace OMA.P84491

open OMA.S_mo_84491

theorem main :
    ((1 + MvPolynomial.X 0 + MvPolynomial.X 1 * MvPolynomial.X 2 : MvPolynomial (Fin 3) (ZMod 2)) + (MvPolynomial.X 0 + MvPolynomial.X 2) =
      1 + MvPolynomial.X 2 + MvPolynomial.X 1 * MvPolynomial.X 2) ∧
    ∀ a b c : ZMod 2, ((1 + a + b * c) + (a + c) : ZMod 2) = 1 + c + b * c := by
  refine ⟨?_, ?_⟩
  · have h : (2 : MvPolynomial (Fin 3) (ZMod 2)) = 0 := by
      have := CharTwo.add_self_eq_zero (1 : MvPolynomial (Fin 3) (ZMod 2))
      simpa [one_add_one_eq_two] using this
    linear_combination (MvPolynomial.X 0 : MvPolynomial (Fin 3) (ZMod 2)) * h
  · decide

end OMA.P84491

theorem OMA.solution : type_of% @OMA.S_mo_84491.main := OMA.P84491.main
