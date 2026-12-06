import OMAStatements.S_mo_437374
import Mathlib

/-!
# Proof of MO 437374: Each component of the cubic map is harmonic

Expands the sum over `Fin 3` and simplifies `MvPolynomial.pderiv` on the explicit cubic
polynomial via `@[simp]` derivation rules (`pderiv_C`, `pderiv_X`, `Pi.single`), closing by `ring`.
-/

private lemma pderiv_two (i : Fin 3) :
    MvPolynomial.pderiv i (2 : MvPolynomial (Fin 3) ℝ) = 0 := by
  rw [← map_ofNat (MvPolynomial.C : ℝ →+* MvPolynomial (Fin 3) ℝ) 2]
  exact MvPolynomial.pderiv_C

private lemma pderiv_three (i : Fin 3) :
    MvPolynomial.pderiv i (3 : MvPolynomial (Fin 3) ℝ) = 0 := by
  rw [← map_ofNat (MvPolynomial.C : ℝ →+* MvPolynomial (Fin 3) ℝ) 3]
  exact MvPolynomial.pderiv_C

theorem OMA.solution : type_of% @OMA.S_mo_437374.main := by
  intro a
  dsimp only
  simp [Fin.sum_univ_three, pderiv_two, pderiv_three]
  ring
