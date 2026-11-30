import OMAStatements.S_mo_405292
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fin.VecNotation

-- The triangular automorphisms (x, y) ↦ (x, y + x^n), with inverse (x, y) ↦ (x, y - x^n),
-- are pairwise different: they send y to y + x^n, and x^n has total degree n.

namespace OMA.P405292

open MvPolynomial

variable {K : Type} [CommRing K]

noncomputable def fwd (n : ℕ) : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 2) K :=
  aeval ![X 0, X 1 + X 0 ^ n]

noncomputable def bwd (n : ℕ) : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 2) K :=
  aeval ![X 0, X 1 - X 0 ^ n]

noncomputable def tri (n : ℕ) : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K :=
  AlgEquiv.ofAlgHom (fwd n) (bwd n)
    (by
      refine MvPolynomial.algHom_ext fun i => ?_
      fin_cases i <;> simp [fwd, bwd])
    (by
      refine MvPolynomial.algHom_ext fun i => ?_
      fin_cases i <;> simp [fwd, bwd])

theorem tri_X1 (n : ℕ) : tri (K := K) n (X 1) = X 1 + X 0 ^ n := by
  simp [tri, fwd]

theorem tri_injective [Nontrivial K] : Function.Injective (tri (K := K)) := by
  intro n m h
  have e := congrArg (fun f : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K => f (X 1)) h
  simp only [tri_X1, add_right_inj] at e
  have := congrArg MvPolynomial.totalDegree e
  rwa [totalDegree_X_pow, totalDegree_X_pow] at this

end OMA.P405292

open OMA.P405292 in
theorem OMA.solution : type_of% @OMA.S_mo_405292.main := by
  intro p _
  exact Infinite.of_injective _ (tri_injective (K := ZMod p))
