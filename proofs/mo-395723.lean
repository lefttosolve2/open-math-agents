import OMAStatements.S_mo_395723
import Mathlib

open OMA.S_mo_395723

theorem OMA.ev0_395723 (a b : ℂ) (p : Polynomial ℂ) :
    ev a b (Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) p) = Polynomial.aeval a p := by
  unfold ev
  rw [AlgHom.toLinearMap_apply, ← Polynomial.aeval_algHom_apply]
  simp

theorem OMA.ev1_395723 (a b : ℂ) (p : Polynomial ℂ) :
    ev a b (Polynomial.aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℂ) p) = Polynomial.aeval b p := by
  unfold ev
  rw [AlgHom.toLinearMap_apply, ← Polynomial.aeval_algHom_apply]
  simp

theorem OMA.solution : type_of% @OMA.S_mo_395723.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have h1 := congrArg (fun f => f (MvPolynomial.X 0 * MvPolynomial.X 1)) h
    simp [L, ev] at h1
  · intro p
    simp only [L, LinearMap.add_apply, LinearMap.sub_apply, OMA.ev0_395723]
    ring
  · intro p
    simp only [L, LinearMap.add_apply, LinearMap.sub_apply, OMA.ev1_395723]
    ring
