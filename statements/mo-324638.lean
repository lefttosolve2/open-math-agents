import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.NoncommRing

/-!
# The vertical term in the quotient of the tautological connection
Source: https://mathoverflow.net/questions/324638

Compute Φ in (*) on a vertical orbit, at a fixed x. The normed algebra
is End(E_x) over the reals. Write g for a smooth gauge curve evaluated
at x, h for its inverse, and z for the value of an adjoint section.
In the right action convention the curve in the fiber is h z g.
Its class downstairs is constant, hence its pullback covariant
derivative is zero. Upstairs the connection in connection-space
directions is trivial, hence B on this vertical vector is exactly
the ordinary derivative of h z g. Since θ of the fundamental vector
is its generator this computes Φ, with ξ the generator evaluated at x.

The two curvature expressions below apply (*) when the upstairs
curvature is zero on the two connection directions. In the right
convention −Φ(Θ) is ad(Θ(x)), so the quoted Θ = −2G_A{a,b} gives the
displayed answer in the question, acting by bracket. The expression
with g z h is included to track the opposite choice of generator:
one must reverse the sign of the curvature representative as well.
A central change of representative never changes the endomorphism.
For the mixed and pure X components Θ is zero and (*) just returns
the tautological curvature. No differentiation of a Green operator
is needed for the question about Φ.
-/

namespace OMA.S_mo_324638

theorem main : ∀ {E : Type} [NormedRing E] [NormedAlgebra ℝ E]
    (g h : ℝ → E) (ξ η : E),
    g 0 = 1 → h 0 = 1 → (∀ t, g t * h t = 1) →
    HasDerivAt g ξ 0 → HasDerivAt h η 0 →
    ∀ z : E,
      HasDerivAt (fun t => h t * z * g t) (z * ξ - ξ * z) 0 ∧
      HasDerivAt (fun t => g t * z * h t) (ξ * z - z * ξ) 0 ∧
      0 - deriv (fun t => h t * z * g t) 0 = ξ * z - z * ξ ∧
      0 - deriv (fun t => g t * z * h t) 0 = (-ξ) * z - z * (-ξ) ∧
      ∀ c : E, (∀ w : E, c * w = w * c) →
        z * (ξ + c) - (ξ + c) * z = z * ξ - ξ * z := by
  sorry

end OMA.S_mo_324638
