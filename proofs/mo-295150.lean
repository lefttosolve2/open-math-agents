import OMAStatements.S_mo_295150
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_295150.main := by
  have h2 : ∀ k, MvPolynomial.pderiv k (2 : MvPolynomial (Fin 7) ℝ) = 0 := fun k => by
    have h := (MvPolynomial.pderiv k).map_algebraMap (2 : ℝ)
    rwa [map_ofNat] at h
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [OMA.S_mo_295150.act, OMA.S_mo_295150.fields, OMA.S_mo_295150.invariants,
      Fin.sum_univ_succ, MvPolynomial.pderiv_X, Pi.single_apply, h2] <;> ring
