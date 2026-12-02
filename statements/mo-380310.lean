import Mathlib

/-!
https://mathoverflow.net/questions/380310

The question asks whether the Busemann boundaries are homeomorphic
by restriction to an orbit in a complete CAT(0) space with a geometric
action, and whether restriction preserves the indicated cocycle.
The orbit is an isometric copy for the pullback metric, and
cocompactness supplies a finite covering radius. Properness is part
of the usual geometric-action setting. The horofunction boundary
is the set of pointwise cluster values of normalized distance
functions along points escaping all bounded sets.

The CAT(0) data are the squared-distance comparison along rays,
the common-base radial comparison, and the quadrilateral
Cauchy–Schwarz inequality. The standard identification of ambient
horofunctions with based rays for proper CAT(0) spaces supplies the
ray representation, as in the question. No such identification
is imposed on the discrete orbit.
Already answered on MathOverflow: yes, in comments and the question's edit.
Credit: @mjkang-estrella
-/

open Set Filter
open scoped Topology

namespace OMA.S_mo_380310

def kernel {X : Type*} [MetricSpace X] (o x : X) (w : X) : ℝ :=
  dist w x - dist o x

def tails {X : Type*} [MetricSpace X] (o : X) (n : ℕ) : Set (X → ℝ) :=
  kernel o '' {x : X | (n : ℝ) ≤ dist o x}

def Horoboundary {X : Type*} [MetricSpace X] (o : X) : Set (X → ℝ) :=
  ⋂ n : ℕ, closure (tails o n)

def UnitRay {X : Type*} [MetricSpace X] (o : X) (r : ℝ → X) : Prop :=
  r 0 = o ∧ ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → dist (r s) (r t) = |s - t|

structure CAT0RayData (X : Type*) [MetricSpace X] (o : X) : Prop where
  quadratic : ∀ (r : ℝ → X), UnitRay o r → ∀ (w : X) (s t : ℝ),
    0 ≤ s → s ≤ t → 0 < t →
    dist w (r s)^2 ≤ (1 - s/t) * dist w o^2 + (s/t) * dist w (r t)^2 -
      (s/t) * (1 - s/t) * t^2
  radial : ∀ (r r' : ℝ → X), UnitRay o r → UnitRay o r' →
    ∀ s t : ℝ, 0 ≤ s → s ≤ t → 0 < t →
      dist (r s) (r' s) ≤ (s/t) * dist (r t) (r' t)
  quadrilateral : ∀ w x y : X,
    |dist w x^2 - dist o x^2 - (dist w y^2 - dist o y^2)| ≤ 2 * dist w o * dist x y
  ray_representation : ∀ h ∈ Horoboundary o,
    ∃ r : ℝ → X, UnitRay o r ∧ ∀ w, Tendsto (fun t : ℝ => dist w (r t) - t) atTop (𝓝 (h w))

theorem main : ∀ {X G : Type*} [MetricSpace X] [ProperSpace X] [Group G] [MetricSpace G]
    (orbit : G → X), Isometry orbit → CAT0RayData X (orbit 1) →
    (∃ R : ℝ, 0 ≤ R ∧ ∀ x : X, ∃ g : G, dist x (orbit g) ≤ R) →
    ∃ E : Horoboundary (orbit 1) ≃ₜ Horoboundary (1 : G),
      (∀ (h : Horoboundary (orbit 1)) (g : G), (E h).val g = h.val (orbit g)) ∧
      (∀ (h : Horoboundary (orbit 1)) (g : G), (E h).val (g⁻¹) = h.val (orbit g⁻¹)) := by
  sorry

end OMA.S_mo_380310
