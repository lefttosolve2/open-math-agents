import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Extrapolation on the p-norm sphere by radial transport

Source: https://mathoverflow.net/questions/90440
Credit: question by Antoine Levitt, solution by @siddsg7.
PR #260234 by @kent234535 proposes a statement about regularity and
the Euclidean case. Here a choice of metric gives closed formulas at every p.

The question asks for a natural extrapolation without prescribing a metric.
Use angular distance, transporting the round sphere by radial projection.
This choice generally differs from the intrinsic metric induced by the
ambient Euclidean inner product on the p-surface. Use round coordinates
for tangent vectors as well. If a velocity is given in ambient coordinates,
the derivative of direction converts it to those coordinates. For p > 1
the resulting geodesic has exactly the supplied ambient initial velocity.
For two observations a and b, take v = logAt b a and evaluate the
geodesic at times 1 and -1. This reverses the sign convention in the
question, where v points away from a.

On the smooth locus these are the exponential and logarithm for the
pullback round Riemannian metric. Globally the angular construction makes
sense even at nonsmooth points (for instance corners when p = 1), by
transporting the smooth structure along the radial bijection. The formulas
below use exact angular distances, so their metric interpretation does
not need ambient differentiability of the p-sphere. The logarithm is
taken off the antipodal cut locus. The reflection itself works everywhere.
-/
namespace OMA.S_mo_90440
open Real
noncomputable section
abbrev Vec (n : ℕ) := EuclideanSpace ℝ (Fin n)
variable {n : ℕ}

def mass (p : ℝ) (x : Vec n) : ℝ := ∑ i, |x i| ^ p
def direction (x : Vec n) : Vec n := ‖x‖⁻¹ • x
def radial (p : ℝ) (x : Vec n) : Vec n := (mass p x ^ (-1/p)) • x
def angular (x y : Vec n) : ℝ := arccos (inner ℝ (direction x) (direction y))

def velocity (b w : Vec n) : Vec n :=
  ‖b‖⁻¹ • w - (inner ℝ b w / ‖b‖^3) • b

def spin (b v : Vec n) (t : ℝ) : Vec n :=
  cos (‖v‖*t) • direction b + sin (‖v‖*t) • direction v

def geodesic (p : ℝ) (b v : Vec n) (t : ℝ) : Vec n := radial p (spin b v t)

def logAt (b a : Vec n) : Vec n :=
  let θ := angular b a
  (θ / sin θ) • (direction a - cos θ • direction b)

def extrapolate (p : ℝ) (b a : Vec n) : Vec n :=
  radial p ((2 * inner ℝ (direction b) (direction a)) • direction b - direction a)

def Claim : Prop :=
  ∀ (n : ℕ) (p : ℝ), 1 ≤ p → ∀ b : Vec n, mass p b = 1 →
    (∀ a : Vec n, mass p a = 1 →
      0 ≤ angular b a ∧ angular b a = angular a b ∧
      (angular b a = 0 ↔ b = a) ∧
      ∀ c : Vec n, mass p c = 1 → angular b c ≤ angular b a + angular a c) ∧
    (∀ (f : ℝ → Vec n) w, f 0 = b → HasDerivAt f w 0 →
      inner ℝ (direction b) (velocity b w) = 0 ∧
      HasDerivAt (fun t => direction (f t)) (velocity b w) 0) ∧
    (1 < p → ∀ (f : ℝ → Vec n) w, f 0 = b → (∀ t, mass p (f t) = 1) →
      HasDerivAt f w 0 → HasDerivAt (geodesic p b (velocity b w)) w 0) ∧
    (∀ v : Vec n, inner ℝ (direction b) v = 0 →
      geodesic p b v 0 = b ∧ (∀ t, mass p (geodesic p b v t) = 1) ∧
      HasDerivAt (fun t => direction (geodesic p b v t)) v 0 ∧
      ∀ s t, ‖v‖ * |s-t| ≤ π →
        angular (geodesic p b v s) (geodesic p b v t) = ‖v‖ * |s-t|) ∧
    (∀ v : Vec n, inner ℝ (direction b) v = 0 →
      (‖v‖ < π → logAt b (geodesic p b v 1) = v) ∧
      (1 < p → Differentiable ℝ (geodesic p b v) ∧
        velocity b (deriv (geodesic p b v) 0) = v)) ∧
    ∀ a : Vec n, mass p a = 1 →
      mass p (extrapolate p b a) = 1 ∧
      angular b (extrapolate p b a) = angular b a ∧
      extrapolate p b (extrapolate p b a) = a ∧
      (angular b a < π →
        inner ℝ (direction b) (logAt b a) = 0 ∧ ‖logAt b a‖ = angular b a ∧
        geodesic p b (logAt b a) 1 = a ∧
        geodesic p b (logAt b a) (-1) = extrapolate p b a)
end
theorem main : Claim := by
  sorry
end OMA.S_mo_90440
