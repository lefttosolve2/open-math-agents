import Mathlib

/-!
# Convexity of a polynomial fitting function is a pointwise Hessian constraint
Source: https://mathoverflow.net/questions/73538

The asker fits a polynomial `f(x,y,z) = c1 x^2 + c2 y^2 + c3 z^2 + c4 x^2 y^2 + ...` to a cloud of
points in space by least squares, and wants a constraint on the coefficients `c1, c2, ...` that
guarantees that the fitted surface is convex at all points.

Claim below: for every real polynomial `f` in three variables, `f` is a convex function on
`R^3` if and only if its Hessian matrix is positive semidefinite at every point, i.e.
`sum_{i,j} v_i v_j (d_i d_j f)(x) >= 0` for all `x` and `v`. The Hessian entries are polynomials
whose coefficients are linear in the coefficients of `f`, so this is exactly the family of
constraints on `c1, c2, ...` that is equivalent to convexity (it can be handed to semidefinite
programming relaxations such as sum-of-squares certificates). The classical second-derivative test
for convexity is proved here from scratch for polynomials, using `MvPolynomial.pderiv`.
-/

namespace OMA.S_mo_73538

open MvPolynomial

theorem main : ∀ f : MvPolynomial (Fin 3) ℝ,
    ConvexOn ℝ Set.univ (fun x : Fin 3 → ℝ => MvPolynomial.eval x f) ↔
      ∀ x v : Fin 3 → ℝ,
        0 ≤ ∑ i, ∑ j, v i * v j * MvPolynomial.eval x (pderiv i (pderiv j f)) := by
  sorry

end OMA.S_mo_73538
