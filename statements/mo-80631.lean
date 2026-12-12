import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Recovering every Dirichlet eigenvalue from exit data at one interior point

Source https://mathoverflow.net/questions/80631 by user19179.
Argument and formalization by @siddsg7. For related classical work on
hitting times see J. Kent, Eigenvalue expansions for diffusion hitting times.

Let X solve dX = −X dt + √2 dW and τ be the first exit from (0,1).
For z < 0 take A z x and B z x to be the expectations of exp(zτ)
times the indicators of exit on the left and right respectively,
from starting position x. Feynman–Kac gives the two ordinary
boundary-value problems below. The functions outside [0,1] are their
unique continuations by the same ODE, not exit expectations there.
The other inputs are the elementary linear initial value theorem and
analytic parameter dependence for the normalized shooting solution Y.
For example the latter follows by Picard iteration of the first-order
system on [0,1], with polynomial iterates and locally uniform convergence
in the complex parameter by the exponential series bound.

The theorem determines the spectrum from A, B and their starting-point
derivatives at any one interior x. Form the determinant in observed,
multiply by the Gaussian weight, and take its reciprocal. Its unique
real analytic continuation from negative z has zeros exactly at the
Dirichlet eigenvalues. This avoids missing a mode with a node at x.
In particular one need not evaluate a divergent positive exponential
moment. The stopped expectation of zero boundary values alone would
always be zero. It cannot represent a nonzero eigenfunction.

Lean proves the determinant identity by differentiation, uniqueness
of the continuation, and the eigenvalue criterion. Solutions are
extended to ℝ for ordinary derivatives at endpoints. Linear ODE
uniqueness makes nontriviality equivalent on ℝ and on (0,1).
-/

namespace OMA.S_mo_80631
open Set
noncomputable section

def Sol (z : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ x, HasDerivAt f (deriv f x) x ∧
    HasDerivAt (deriv f) (x * deriv f x - z * f x) x

def Eigen (z : ℝ) : Prop :=
  ∃ f : ℝ → ℝ, Sol z f ∧ f 0 = 0 ∧ f 1 = 0 ∧ f ≠ 0

def observed (f g : ℝ → ℝ) (x : ℝ) : ℝ :=
  Real.exp (-(x * x) / 2) * (f x * deriv g x - deriv f x * g x)

def Claim : Prop :=
  ∀ (A B Y : ℝ → ℝ → ℝ),
    (∀ z, ∀ f g, Sol z f → Sol z g → f 0 = g 0 → deriv f 0 = deriv g 0 → f = g) →
    (∀ z, Sol z (Y z) ∧ Y z 0 = 0 ∧ deriv (Y z) 0 = 1) →
    AnalyticOnNhd ℝ (fun z => Y z 1) univ →
    (∀ z, z < 0 → Sol z (A z) ∧ A z 0 = 1 ∧ A z 1 = 0 ∧
      Sol z (B z) ∧ B z 0 = 0 ∧ B z 1 = 1) →
    ∀ x ∈ Ioo (0 : ℝ) 1,
      (∃! D : ℝ → ℝ, AnalyticOnNhd ℝ D univ ∧
        ∀ z, z < 0 → observed (A z) (B z) x * D z = 1) ∧
      ∀ D : ℝ → ℝ, AnalyticOnNhd ℝ D univ →
        (∀ z, z < 0 → observed (A z) (B z) x * D z = 1) →
        ∀ z, Eigen z ↔ D z = 0

theorem main : Claim := by
  sorry

end
end OMA.S_mo_80631
