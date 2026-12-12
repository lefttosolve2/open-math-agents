import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Tubes about horizontal geodesics in a hyperbolic surface times a circle

Source: https://mathoverflow.net/questions/60205
Credit: question by Ethan Fetaya, solution by @siddsg7.
See M. Freedman, Z₂-Systolic-Freedom, condition (1.2) on page 115,
https://msp.org/gtm/1999/02/gtm-1999-02-006p.pdf#page=4.

Use the Fermi coordinates of the question around a simple closed geodesic
in a fiber, as for a surgery core. The longitudinal coordinate t is periodic.
The metric is dρ² + dz² + w(ρ,z)² dt², originally w = cosh ρ.
Use a collar inside an open product chart around the fiber, small enough
that twice the desired tube radius still lies in the chart. The adjustment
is independent of t, even in both normal coordinates, and agrees with the
old metric beyond that collar. Thus it descends and extends by the original
metric, without changing the monodromy.

The normal circle is (r sin θ,r cos θ). We verify the distance by bounding
all C¹ lengths from the core and exhibiting radial segments. The bound is
local as well: a path leaving the coordinate collar must first reach its
outer radius. Substitution gives the first fundamental form
r² dθ² + a(θ)² dt². Its only nonzero Christoffel symbols can be
Γ^θ_tt and Γ^t_θt = Γ^t_tθ. The curvature below is R^θ_{tθt}/a².
At θ = 0 it is −1 in the product metric. A smooth change of metric fixes
this for the intended surgery tubes, with length distortion at most
cosh(2ε). This is a local construction, not a claim about the surgery
argument as a whole.
-/

namespace OMA.S_mo_60205
open Real
open scoped ContDiff
noncomputable section

abbrev Warp := ℝ × ℝ → ℝ
def original : Warp := fun u => cosh u.1
def cutoff (ε q : ℝ) := smoothTransition ((q - ε^2)/(3*ε^2))
def adjusted (ε : ℝ) : Warp := fun u =>
  1 + cutoff ε (u.1^2 + u.2^2) * (cosh u.1 - 1)
def form (w : Warp) (u : ℝ × ℝ) (dρ dz dt : ℝ) :=
  dρ^2 + dz^2 + (w u * dt)^2

def circle (r θ : ℝ) : ℝ × ℝ := (r * sin θ, r * cos θ)
def boundary (w : Warp) (r θ : ℝ) := w (circle r θ)
def gamma (r : ℝ) (a : ℝ → ℝ) (θ : ℝ) := -(a θ * deriv a θ) / r^2
def curvature (r : ℝ) (a : ℝ → ℝ) (θ : ℝ) :=
  (deriv (gamma r a) θ - gamma r a θ * (deriv a θ / a θ)) / (a θ)^2
def Flat (w : Warp) (r : ℝ) := ∀ θ, curvature r (boundary w r) θ = 0

def lengths (w : Warp) (u : ℝ × ℝ) (t₁ : ℝ) : Set ℝ :=
  {L | ∃ x z t : ℝ → ℝ, ContDiff ℝ 1 x ∧ ContDiff ℝ 1 z ∧ ContDiff ℝ 1 t ∧
    x 0 = 0 ∧ z 0 = 0 ∧ x 1 = u.1 ∧ z 1 = u.2 ∧ t 1 = t₁ ∧
    L = ∫ s in (0:ℝ)..1, √(form w (x s, z s) (deriv x s) (deriv z s) (deriv t s))}

def Claim : Prop :=
  (∀ (w : Warp), Continuous w → ∀ r : ℝ, 0 < r → ∀ θ t, IsLeast (lengths w (circle r θ) t) r) ∧
  (∀ w r θ v t, form w (circle r θ) (r*cos θ*v) (-r*sin θ*v) t =
    r^2 * v^2 + (boundary w r θ * t)^2) ∧
  (∀ r, 0 < r → curvature r (boundary original r) 0 = -1 ∧ ¬ Flat original r) ∧
  ∀ ε : ℝ, 0 < ε →
    ContDiff ℝ ∞ (adjusted ε) ∧
    (∀ u : ℝ × ℝ, 1 ≤ adjusted ε u ∧ adjusted ε u ≤ original u ∧
      original u ≤ cosh (2*ε) * adjusted ε u ∧
      (u.1^2 + u.2^2 ≤ ε^2 → adjusted ε u = 1) ∧
      ((2*ε)^2 ≤ u.1^2 + u.2^2 → adjusted ε u = original u)) ∧
    ∀ r, 0 < r → (Flat (adjusted ε) r ↔ r ≤ ε)

end
theorem main : Claim := by
  sorry
end OMA.S_mo_60205
