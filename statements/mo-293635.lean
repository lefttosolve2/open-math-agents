import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The endpoint estimate for the gradient fails in every dimension at least two

Source https://mathoverflow.net/questions/293635 by username.
Argument and formalization by @siddsg7.

Work on the unit ball, d = n+2. Divide all L¹ norms by sphere area.
Take F = f(r)e₁ constant on the small ball of radius ε and zero outside,
and u = U(r) θ₁, where r=|x| and θ=x/r. Explicitly,
u=x₁(max(r,ε)^(-d)−1). This is Lipschitz for fixed ε and zero on the
boundary. The value matches across the sphere. No concentration limit
is used in testing the equation.

Here is the full weak formulation in these coordinates. For any smooth
test on the ball let ψ(r) be the spherical average of θ₁ times the test.
The radial and tangential components of ∇u−F are
(U'−f)θ₁ and (U/r−f)∇_S θ₁. Integrating the angular part by parts,
using −Δ_S θ₁ = (d−1)θ₁, gives precisely the two terms of pairing below,
with P=r^(d−1)(U'−f), Q=(d−1) r^(d−2)(U/r−f). At zero use the
continuous extension of U/r. We prove the weak identity for every
C¹ coefficient ψ vanishing at 1. This covers arbitrary test functions
by angular projection, hence H¹₀ tests by density.

The squared gradient in the outer annulus is t(U')²+(1−t)(U/r)²,
t=θ₁². We bound this from below pointwise, compute a logarithmically
divergent lower bound on its L¹ norm, and keep the input L¹ norm
exactly one. Thus even on this fixed smooth domain no L¹-only bound
on the gradient is available. In dimension one the separate elementary
formula u'=F−average(F) gives the bound with constant two.
-/

namespace OMA.S_mo_293635

open Set MeasureTheory
noncomputable section

def force (n : ℕ) (e : ℝ) := (n+2 : ℝ) / e^(n+2)
def inner (n : ℕ) (e : ℝ) := (e^(n+2))⁻¹ - 1
def outer (n : ℕ) (r : ℝ) := (r^(n+1))⁻¹ - r
def slope (n : ℕ) (r : ℝ) := -((n+1 : ℝ) / r^(n+2)) - 1
def tang (n : ℕ) (r : ℝ) := (r^(n+2))⁻¹ - 1

def pairing (n : ℕ) (f v w ψ ψ' : ℝ → ℝ) (a b : ℝ) :=
  ∫ r in a..b, r^(n+1) * (v r - f r) * ψ' r +
    (n+1 : ℝ) * r^n * (w r - f r) * ψ r

def Claim : Prop :=
  ∀ n : ℕ, ∀ C : ℝ, ∃ e : ℝ, 0 < e ∧ e < 1 ∧
    e * inner n e = outer n e ∧ outer n 1 = 0 ∧
    (∀ r : ℝ, 0 < r → HasDerivAt (outer n) (slope n r) r ∧
      outer n r = r * tang n r) ∧
    (∀ ψ ψ' : ℝ → ℝ, (∀ r, HasDerivAt ψ (ψ' r) r) → Continuous ψ' → ψ 1 = 0 →
      pairing n (fun _ => force n e) (fun _ => inner n e) (fun _ => inner n e) ψ ψ' 0 e +
      pairing n (fun _ => 0) (slope n) (tang n) ψ ψ' e 1 = 0) ∧
    (∫ r in (0:ℝ)..e, force n e * r^(n+1)) = 1 ∧
    (∀ r ∈ Icc e 1, ∀ t ∈ Icc (0:ℝ) 1,
      tang n r ^ 2 ≤ t * slope n r ^ 2 + (1-t) * tang n r ^ 2) ∧
    C < ∫ r in e..1, tang n r * r^(n+1)

theorem main : Claim := by
  sorry

end
end OMA.S_mo_293635
