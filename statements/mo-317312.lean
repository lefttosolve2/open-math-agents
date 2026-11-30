import Mathlib

/-!
# First-order optimality for nonsmooth convex minimization

MathOverflow 317312 and its answer discuss why first-order conditions suffice.
https://mathoverflow.net/questions/317312
https://mathoverflow.net/a/322028

On a convex feasible set, global minimization is equivalent to a zero
feasible subgradient and to nonnegative slopes on sufficiently short
segments in each feasible direction. Taking the feasible set to be
the whole space gives the unconstrained version.
-/

open Filter Set Topology

namespace OMA.S_mo_317312

def feasibleSubdifferential {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Set E) (f : E → ℝ) (x : E) : Set (E →L[ℝ] ℝ) :=
  {p | ∀ y ∈ s, f x + p (y - x) ≤ f y}

theorem main : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} {f : E → ℝ} {x : E} (hx : x ∈ s) (hf : ConvexOn ℝ s f),
    (IsMinOn f s x ↔ 0 ∈ feasibleSubdifferential s f x) ∧
    (IsMinOn f s x ↔ IsLocalMinOn f s x) ∧
    (IsMinOn f s x ↔ ∀ y ∈ s, ∀ᶠ t in 𝓝[>] (0 : ℝ),
      0 ≤ (f ((1 - t) • x + t • y) - f x) / t) := by
  sorry

end OMA.S_mo_317312
