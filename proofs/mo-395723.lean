import OMAStatements.S_mo_395723
import Mathlib

open OMA.S_mo_395723

theorem OMA.solution : type_of% @OMA.S_mo_395723.main := by
  have hev : ∀ (a b : ℂ) (p : Polynomial ℂ) (i : Fin 2),
      ev a b (Polynomial.aeval (MvPolynomial.X i : MvPolynomial (Fin 2) ℂ) p) =
        Polynomial.aeval (![a, b] i) p := by
    intro a b p i
    simp only [ev, AlgHom.toLinearMap_apply]
    rw [← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X]
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have := LinearMap.congr_fun h (MvPolynomial.X 0 * MvPolynomial.X 1)
    simp [L, ev] at this
  · intro p
    simp only [L, LinearMap.sub_apply, LinearMap.add_apply, hev]
    simp
  · intro p
    simp only [L, LinearMap.sub_apply, LinearMap.add_apply, hev]
    simp
