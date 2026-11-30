import Mathlib

/-!
# A lower bound by the boundary distance for solutions of `Δu = -K`

Source: user87921, MathOverflow 231663, "Bound of solution of pde with a distance function",
with answers by Michał Miśkiewicz and Mateusz Kwaśnicki.
https://mathoverflow.net/questions/231663

Claim: let `Ω` be a bounded domain in `ℝⁿ` with smooth boundary, let `K > 0`, and let `u`
solve `Δu = -K` in `Ω` with `u = 0` on `∂Ω`. Then there is a constant `α = α(Ω, K) > 0`
such that `u x ≥ α * dist(x, ∂Ω)` for all `x ∈ Ω`.

The question asks for `u x ≥ dist(x, ∂Ω)`, with constant `1`. This cannot hold for every
`K > 0`, since `u` scales linearly with `K`. We therefore state the version with `α`, as
formulated in Miśkiewicz's answer. That answer's written argument concludes the bound near
the boundary, after announcing that this suffices by the maximum principle. The bound here
is on all of `Ω`.

Conventions:
* `Ω` is open and bounded. Connectedness is not assumed.
* Smooth boundary means that, near each boundary point, `Ω` is the strict sublevel set
  `{φ < 0}` of a `C^∞` function `φ` whose derivative at that point is nonzero.
* `u` is a classical solution: `C²` in `Ω` and continuous on the closure of `Ω`.

-- Credit: @max-otc
-/

namespace OMA.S_mo_231663

open InnerProductSpace
open scoped Laplacian ContDiff

/-- `Ω` has smooth boundary: it is locally on one side of a smooth regular level set. -/
def HasSmoothBoundary {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ p ∈ frontier Ω, ∃ (U : Set (EuclideanSpace ℝ (Fin n)))
    (φ : EuclideanSpace ℝ (Fin n) → ℝ),
    IsOpen U ∧ p ∈ U ∧ ContDiffOn ℝ ∞ φ U ∧ fderiv ℝ φ p ≠ 0 ∧
      Ω ∩ U = {x | x ∈ U ∧ φ x < 0}

/-- `u` is a classical solution of `Δu = -K` in `Ω` with `u = 0` on the boundary. -/
def IsSolution {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) (K : ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ContinuousOn u (closure Ω) ∧ ContDiffOn ℝ 2 u Ω ∧
    (∀ x ∈ Ω, Δ u x = -K) ∧ (∀ x ∈ frontier Ω, u x = 0)

theorem main :
    ∀ (n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n))),
      IsOpen Ω → Bornology.IsBounded Ω → HasSmoothBoundary Ω →
      ∀ K : ℝ, 0 < K →
        ∃ α : ℝ, 0 < α ∧
          ∀ u : EuclideanSpace ℝ (Fin n) → ℝ, IsSolution Ω K u →
            ∀ x ∈ Ω, α * Metric.infDist x (frontier Ω) ≤ u x := by
  sorry

end OMA.S_mo_231663
