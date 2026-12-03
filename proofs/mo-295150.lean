import OMAStatements.S_mo_295150
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_295150.main := by
  intro i j
  have h2 : ∀ k : Fin 7, MvPolynomial.pderiv k (2 : MvPolynomial (Fin 7) ℝ) = 0 := by
    intro k
    rw [show (2 : MvPolynomial (Fin 7) ℝ) = MvPolynomial.C 2 from (map_ofNat MvPolynomial.C 2).symm]
    exact MvPolynomial.pderiv_C
  fin_cases i <;> fin_cases j <;>
    simp [OMA.S_mo_295150.act, OMA.S_mo_295150.fields, OMA.S_mo_295150.invariants,
      Fin.sum_univ_seven, h2] <;> ring
