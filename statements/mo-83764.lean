import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Coordinate and input changes preserving a control system

MathOverflow 83764. https://mathoverflow.net/questions/83764
In local Euclidean coordinates, test whether x = ψ(y) and u₂ = M(y)u₁
preserve the same control law F along all differentiable state curves and
input signals. The criterion equates the original control map at ψ(y) with
the transformed control map at y followed by the coordinate Jacobian.
-/

namespace OMA.S_mo_83764

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

theorem main :
    ∀ {n m : ℕ} (U : Set (E n)) (ψ : E n → E n)
      (J : E n → E n ≃L[ℝ] E n) (F : E n → E m →L[ℝ] E n)
      (M : E n → E m →L[ℝ] E m),
    (∀ y ∈ U, HasFDerivAt ψ (J y : E n →L[ℝ] E n) y) →
    ((∀ (γ : ℝ → E n) (v : E n), γ 0 ∈ U → HasDerivAt γ v 0 →
        ∀ u : ℝ → E m,
          HasDerivAt (ψ ∘ γ) (F (ψ (γ 0)) (u 0)) 0 ↔
          HasDerivAt γ (F (γ 0) (M (γ 0) (u 0))) 0) ↔
      ∀ y ∈ U, F (ψ y) = (J y : E n →L[ℝ] E n).comp ((F y).comp (M y))) := by
  sorry

end OMA.S_mo_83764
