import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Convex.Segment
import Mathlib.Data.Set.Card

/-!
# Graphs quasi-isometric to a plane

Source: https://mathoverflow.net/questions/257413

The source asks: if a planar graph `Γ` is quasi-isometric to the Euclidean plane `ℝ²`, must its
growth function `g(r)` with respect to any base vertex `o` (the number of vertices at path
distance at most `r` from `o`) be quadratic?

Conventions:
* `Γ` is a connected, locally finite simple graph (`G.Connected` and every vertex has finite
  `G.neighborSet`), so every metric ball `{v | G.dist o v ≤ r}` is finite and `g(r)` is its
  cardinality `Set.ncard`.
* Planarity is formalized via a straight-line embedding into `ℝ² = EuclideanSpace ℝ (Fin 2)`
  (`IsStraightLinePlanar`): an injective vertex map whose open edge segments are pairwise disjoint
  and contain no embedded vertices.
* `QuasiIsometricToPlane` is the standard quasi-isometry condition between `(V, G.dist)` and `ℝ²`.
* `HasQuadraticGrowth` states `c * r² ≤ g(r) ≤ C * r²` for all `r ≥ 1` and some `c > 0`, `C`.
-/

namespace OMA.S_mo_257413

/-- A simple graph is straight-line planar if its vertices embed injectively into `ℝ²` so that no
vertex lies on the open segment of any edge and distinct edges have disjoint open segments. -/
def IsStraightLinePlanar {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ pos : V → EuclideanSpace ℝ (Fin 2),
    Function.Injective pos ∧
    (∀ u v w : V, G.Adj u v → pos w ∉ openSegment ℝ (pos u) (pos v)) ∧
    (∀ u₁ v₁ u₂ v₂ : V, G.Adj u₁ v₁ → G.Adj u₂ v₂ →
      (s(u₁, v₁) : Sym2 V) ≠ s(u₂, v₂) →
      Disjoint (openSegment ℝ (pos u₁) (pos v₁)) (openSegment ℝ (pos u₂) (pos v₂)))

/-- A graph is quasi-isometric to the Euclidean plane `ℝ²` under its path metric `G.dist`. -/
def QuasiIsometricToPlane {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ (φ : V → EuclideanSpace ℝ (Fin 2)) (L C : ℝ),
    1 ≤ L ∧ 0 ≤ C ∧
    (∀ u v : V,
      (G.dist u v : ℝ) / L - C ≤ dist (φ u) (φ v) ∧
      dist (φ u) (φ v) ≤ L * (G.dist u v : ℝ) + C) ∧
    (∀ p : EuclideanSpace ℝ (Fin 2), ∃ v : V, dist p (φ v) ≤ C)

/-- The growth function `g(r)`: number of vertices at path distance at most `r` from `o`. -/
noncomputable def growth {V : Type} (G : SimpleGraph V) (o : V) (r : ℕ) : ℕ :=
  Set.ncard {v : V | G.dist o v ≤ r}

/-- A growth function is quadratic if `c * r² ≤ g(r) ≤ C * r²` for all `r ≥ 1`. -/
def HasQuadraticGrowth {V : Type} (G : SimpleGraph V) (o : V) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ ∀ r : ℕ, 1 ≤ r →
    c * (r : ℝ) ^ 2 ≤ (growth G o r : ℝ) ∧ (growth G o r : ℝ) ≤ C * (r : ℝ) ^ 2

/-- Must every connected locally finite planar graph quasi-isometric to `ℝ²` have quadratic
vertex-ball growth? -/
theorem main :
    ∀ (V : Type) (G : SimpleGraph V),
      G.Connected →
      (∀ v : V, (G.neighborSet v).Finite) →
      IsStraightLinePlanar G →
      QuasiIsometricToPlane G →
      ∀ o : V, HasQuadraticGrowth G o := by
  sorry

end OMA.S_mo_257413
