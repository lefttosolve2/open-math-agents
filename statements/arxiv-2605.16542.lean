import Mathlib.Combinatorics.SimpleGraph.Copy

/-!
# Proposed Folkman existence statement for human review

Problem: arxiv-2605.16542
Credit: @wjwesley
Related review: https://github.com/lefttosolve2/open-math-agents/issues/100806
Complete proof and provenance: https://github.com/lefttosolve2/open-math-agents/issues/138523

Source: Hassan, Radziszowski, and Van Overberghe, arXiv:2605.16542v1,
Section 6, printed page 18, Problem 1:
https://arxiv.org/html/2605.16542v1

This replaces the unrelated triangular-number identity with the edge
Folkman existence question in Problem 1. The correction requires human
statement review under the repository's protocol. Path subscripts count vertices.
The arrow relation concerns two colours of unordered edges. SimpleGraph.Free
excludes ordinary subgraph copies, permitting extra edges on the image.
-/

namespace OMA.S_arxiv_2605_16542

universe u

/-- The disjoint union of a two-vertex path and a three-vertex path. -/
def p2UnionP3 : SimpleGraph (Fin 5) where
  Adj x y :=
    (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) ∨
    (x = 2 ∧ y = 4) ∨ (x = 4 ∧ y = 2) ∨
    (x = 3 ∧ y = 4) ∨ (x = 4 ∧ y = 3)
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

/-- An actual unordered edge of the graph. -/
def edge {V : Type u} {G : SimpleGraph V} {a b : V} (h : G.Adj a b) :
    G.edgeSet := ⟨s(a, b), h⟩

/-- A monochromatic triangle; adjacency forces its vertices to be distinct. -/
def HasMonochromaticTriangle {V : Type u} (G : SimpleGraph V) {r : ℕ}
    (color : G.edgeSet → Fin r) : Prop :=
  ∃ (a b c : V) (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a),
    color (edge hab) = color (edge hbc) ∧
    color (edge hbc) = color (edge hca)

/-- Every colouring of the actual unordered edges has a monochromatic triangle. -/
def ArrowsTriangle {V : Type u} (G : SimpleGraph V) (r : ℕ) : Prop :=
  ∀ color : G.edgeSet → Fin r, HasMonochromaticTriangle G color

/-- A finite two-colour triangle edge-Ramsey graph excluding the literal
complement of P₂ disjoint-union P₃ as an ordinary subgraph. -/
theorem main :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      ArrowsTriangle G 2 ∧ (p2UnionP3ᶜ).Free G := by sorry

end OMA.S_arxiv_2605_16542
