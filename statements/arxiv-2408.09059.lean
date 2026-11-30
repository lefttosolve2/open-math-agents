import Mathlib

/-!
# B-colourings of planar and outerplanar graphs of large maximum degree

Source: https://arxiv.org/abs/2408.09059 (v2), Conjecture 1.7
(András Gyárfás, Ryan R. Martin, Miklós Ruszinkó, Gábor N. Sárközy,
"Proper edge colorings of planar graphs with rainbow C_4-s")
Credit: @leyanpan

A proper edge colouring of a graph `G` is a B-colouring if every 4-cycle of `G` is coloured
with four different colours; `q_B(G)` is the smallest number of colours of a B-colouring.

Conjecture 1.7: "For large enough Δ = Δ(G) we have q_B(G) ≤ 2Δ for any planar G and
q_B(G) ≤ Δ for any outerplanar G."

Conventions.
* Graphs are finite and simple, on the vertex set `Fin n`. A 4-cycle is a subgraph isomorphic
  to `C_4`, not necessarily induced: vertices `a ~ b ~ c ~ d ~ a` with `a ≠ c` and `b ≠ d`.
* `q_B(G) ≤ k` is stated as the existence of a B-colouring with colours in `Fin k` (more
  colours never hurt), which avoids an infimum.
* "For large enough Δ" is a threshold `D`: the bound is claimed for every graph of the class
  whose maximum degree is at least `D`. The two parts are stated with their own thresholds,
  which is the same as one common threshold.
* Planar: the graph has a straight-line drawing in the plane without crossings (Fáry's
  theorem). Outerplanar: it has such a drawing with all vertices on the unit circle; this is
  the usual definition (a plane drawing with all vertices on the outer face), because an
  outerplanar graph is a spanning subgraph of a triangulated polygon.
-/

namespace OMA.S_arxiv_2408_09059

/-- `col` is a B-colouring of `G`: two distinct edges with a common end have different colours,
and the four edges of every 4-cycle `a ~ b ~ c ~ d ~ a` have four different colours. -/
def IsBColouring {V α : Type} (G : SimpleGraph V) (col : Sym2 V → α) : Prop :=
  (∀ e ∈ G.edgeSet, ∀ f ∈ G.edgeSet, e ≠ f → (∃ v, v ∈ e ∧ v ∈ f) → col e ≠ col f) ∧
  ∀ a b c d : V, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a → a ≠ c → b ≠ d →
    ([s(a, b), s(b, c), s(c, d), s(d, a)].map col).Nodup

/-- A straight-line drawing of `G` without crossings: distinct points for the vertices, no
vertex on the segment of an edge it is not an end of, and distinct edges have disjoint open
segments. -/
def IsPlaneDrawing {V : Type} (G : SimpleGraph V) (p : V → ℝ × ℝ) : Prop :=
  Function.Injective p ∧
  (∀ u v w, G.Adj u v → w ≠ u → w ≠ v → p w ∉ segment ℝ (p u) (p v)) ∧
  ∀ u v x y, G.Adj u v → G.Adj x y → s(u, v) ≠ s(x, y) →
    Disjoint (openSegment ℝ (p u) (p v)) (openSegment ℝ (p x) (p y))

/-- `G` is planar. -/
def IsPlanar {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ p : V → ℝ × ℝ, IsPlaneDrawing G p

/-- `G` is outerplanar: it has a drawing without crossings with all vertices on a circle. -/
def IsOuterplanar {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ p : V → ℝ × ℝ, IsPlaneDrawing G p ∧ ∀ v, (p v).1 ^ 2 + (p v).2 ^ 2 = 1

/-- Conjecture 1.7 of Gyárfás, Martin, Ruszinkó and Sárközy. -/
theorem main :
    (∃ D : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      D ≤ G.maxDegree → IsPlanar G →
        ∃ col : Sym2 (Fin n) → Fin (2 * G.maxDegree), IsBColouring G col) ∧
    (∃ D : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      D ≤ G.maxDegree → IsOuterplanar G →
        ∃ col : Sym2 (Fin n) → Fin G.maxDegree, IsBColouring G col) := by
  sorry

end OMA.S_arxiv_2408_09059
