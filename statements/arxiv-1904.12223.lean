import Mathlib

/-!
# On sets in ℝ^d with DC distance function

Source: https://arxiv.org/abs/1904.12223
Credit: Sudharsan Rajendiran

The paper (arXiv 1904.12223) studies closed sets `F ⊆ ℝ^d` whose distance function
`dist(·, F)` is DC, i.e. a difference of two convex functions on `ℝ^d`. It proves that if
`F ⊆ ℝ²` is the graph of a DC function `g : ℝ → ℝ`, then `dist(·, F)` is DC, and that for
`d > 1` the same holds when `g : ℝ^(d-1) → ℝ` is semiconcave; the abstract says that the case
of a general DC function `g` remains open.

The abstract poses this as an open question without a conjectured answer; we state the
positive answer (suggested by the proved special cases) for the open range `d ≥ 3`.

Conventions: `n = d - 1 ≥ 2`. The function `g` is defined on `Fin n → ℝ` (being DC is an
affine notion, so the choice of norm is irrelevant). The ambient space is
`EuclideanSpace ℝ (Fin (n + 1))` with the Euclidean distance, and a point `x` lies on the
graph of `g` when its last coordinate equals `g` of its first `n` coordinates. The distance
function is `Metric.infDist`.
-/

namespace OMA.S_arxiv_1904_12223

/-- A real function on a real vector space is DC if it is a difference of two convex
functions on the whole space. -/
def IsDC {E : Type*} [AddCommGroup E] [Module ℝ E] (f : E → ℝ) : Prop :=
  ∃ u v : E → ℝ, ConvexOn ℝ Set.univ u ∧ ConvexOn ℝ Set.univ v ∧ f = u - v

/-- The graph of `g : ℝ^n → ℝ` as a subset of Euclidean `ℝ^(n+1)`. -/
def graphSet (n : ℕ) (g : (Fin n → ℝ) → ℝ) : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
  {x | x.ofLp (Fin.last n) = g (fun i => x.ofLp (Fin.castSucc i))}

/-- For every `d = n + 1 ≥ 3` and every DC function `g : ℝ^(d-1) → ℝ`, the Euclidean distance
function to the graph of `g` is DC on `ℝ^d`. -/
theorem main : ∀ n : ℕ, 2 ≤ n → ∀ g : (Fin n → ℝ) → ℝ, IsDC g →
    IsDC (fun x : EuclideanSpace ℝ (Fin (n + 1)) => Metric.infDist x (graphSet n g)) := by sorry

end OMA.S_arxiv_1904_12223
