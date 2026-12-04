import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open scoped ContDiff TensorProduct

/-!
# A counterexample to the flat trace implication

Source: https://mathoverflow.net/questions/272355

Scope: Edit 2, the question on flat Euclidean three-space with the tensor trace
taken before applying the target-metric contraction. The constant orthonormal
frame identifies every tangent fiber with the same Euclidean space. In the
induced exterior basis the flat covariant derivative differentiates scalar
coordinates. We use the divergence sign displayed in Edit 2.
-/

namespace OMA.S_mo_272355

noncomputable section

abbrev E := EuclideanSpace ℝ (Fin 3)
abbrev Two := ⋀[ℝ]^2 E

def axis (i : Fin 3) : E := EuclideanSpace.basisFun (Fin 3) ℝ i

def wedgeBasis :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.exteriorPower 2

/-- The actual exterior square of the Fréchet derivative, evaluated on frame vectors. -/
def wedgeAt (f : E → E) (p : E) (i j : Fin 3) : Two :=
  exteriorPower.map 2 (fderiv ℝ f p).toLinearMap
    (exteriorPower.ιMulti ℝ 2 ![axis i, axis j])

/-- The flat divergence of the exterior square of the derivative, expressed in
the constant exterior frame. The argument j gives the remaining frame slot. -/
def flatDelta (f : E → E) (p : E) (j : Fin 3) : Two :=
  ∑ s, (∑ i : Fin 3, (fderiv ℝ (fun q => wedgeBasis.coord s (wedgeAt f q i j)) p)
    (axis i)) • wedgeBasis s

/-- Contraction over the two domain indices in the orthonormal frame, before
any contraction in the target. -/
def flatTrace (f : E → E) (p : E) : E ⊗[ℝ] Two :=
  ∑ i : Fin 3, (fderiv ℝ f p (axis i)) ⊗ₜ[ℝ] (flatDelta f p i)

def Target : Prop :=
  ∃ f : E → E, ContDiff ℝ ∞ f ∧
    (∀ p, flatTrace f p = 0) ∧
    (∀ p, ∃ j, flatDelta f p j ≠ 0)

/-- Even the stronger flat tensor trace equation does not imply zero divergence. -/
theorem main : Target := by
  sorry

end

end OMA.S_mo_272355
