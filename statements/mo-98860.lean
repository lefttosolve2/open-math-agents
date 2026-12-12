import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Data.Real.Basic
/-!
# Drawing a stroke on an implicit algebraic curve

Source: https://mathoverflow.net/questions/98860
Credit: @siddsg7. Misha suggested retaining a polynomial drive in
the comments and referred to https://arxiv.org/abs/math/9803150.

Approximate any continuous stroke uniformly in its time order. A
single polynomial equation contains the drawn path. The polynomial
drive never stops, and only finitely many times can land on the
singular locus of the implicit equation. Retain the time coordinate
to disambiguate crossings. The lifted stroke (t,p(t),q(t)) is a graph
with unique output at each time, even when the planar trace crosses
itself. The approximation concerns this traced path. It does not
assert that the whole zero set is near the drawing or that a planar
curve following an arbitrary signature has no crossings.

Algorithm: approximate coordinates to half tolerance, e.g. by
Bernstein polynomials. Tilt p slightly so its derivative at 0 is
nonzero. Avoid finitely many slopes when tilting q. For increasing
total degrees D solve for a nontrivial linear dependence of
p^i q^j with i+j ≤ D by coefficient elimination. Stop at the first
success. Minimality makes at least one partial derivative nonzero
after substitution, giving the finite exception guarantee.
-/
namespace OMA.S_mo_98860
open Polynomial
abbrev Curve := MvPolynomial Bool ℝ
noncomputable def xy (p q : ℝ[X]) (t : ℝ) (i : Bool) : ℝ :=
  if i then q.eval t else p.eval t

def Claim : Prop :=
  ∀ f g : ℝ → ℝ, ContinuousOn f (Set.Icc 0 1) → ContinuousOn g (Set.Icc 0 1) →
    ∀ ε : ℝ, 0 < ε → ∃ (p q : ℝ[X]) (F : Curve),
      F ≠ 0 ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, |p.eval t - f t| < ε ∧ |q.eval t - g t| < ε) ∧
      (∀ t : ℝ, (derivative p).eval t ≠ 0 ∨ (derivative q).eval t ≠ 0) ∧
      (∀ t : ℝ, MvPolynomial.eval (xy p q t) F = 0) ∧
      Set.Finite {t : ℝ | ∀ i, MvPolynomial.eval (xy p q t) (MvPolynomial.pderiv i F) = 0}
theorem main : Claim := by
  sorry
end OMA.S_mo_98860
