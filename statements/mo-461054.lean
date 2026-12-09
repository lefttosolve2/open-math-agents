import Mathlib

/-!
# Partitioning a square into non-congruent triangles of equal area and perimeter

Source: https://mathoverflow.net/questions/461054
Credit: @petepp2

The plane cannot be tiled by pairwise non-congruent triangles all having the same area and the
same perimeter (arXiv:1711.04504). Can a square be partitioned into finitely many pairwise
non-congruent triangles, all with the same area and the same perimeter?

A triangle is the convex hull of three affinely independent points. A partition means the
triangles cover the unit square and have pairwise disjoint interiors. Two triangles are congruent
exactly when their multisets of side lengths agree (SSS). We state the positive answer.
-/

namespace OMA.S_mo_461054

/-- The Euclidean plane. -/
abbrev P2 := EuclideanSpace ℝ (Fin 2)

/-- The closed triangle with vertices `t = (a, b, c)`. -/
def tri (t : P2 × P2 × P2) : Set P2 := convexHull ℝ {t.1, t.2.1, t.2.2}

/-- The multiset of side lengths. -/
noncomputable def sides (t : P2 × P2 × P2) : Multiset ℝ :=
  {dist t.1 t.2.1, dist t.2.1 t.2.2, dist t.2.2 t.1}

/-- The perimeter. -/
noncomputable def perim (t : P2 × P2 × P2) : ℝ := dist t.1 t.2.1 + dist t.2.1 t.2.2 + dist t.2.2 t.1

/-- The unit square. -/
def square : Set P2 := convexHull ℝ {!₂[0, 0], !₂[1, 0], !₂[1, 1], !₂[0, 1]}

/-- MathOverflow 461054: the unit square is partitioned into pairwise non-congruent triangles of
equal area and equal perimeter. -/
theorem main : ∃ (n : ℕ) (T : Fin n → P2 × P2 × P2),
    (∀ i, AffineIndependent ℝ ![(T i).1, (T i).2.1, (T i).2.2]) ∧
    (⋃ i, tri (T i)) = square ∧
    Pairwise (fun i j => Disjoint (interior (tri (T i))) (interior (tri (T j)))) ∧
    (∃ (A : ENNReal) (L : ℝ), ∀ i, MeasureTheory.volume (tri (T i)) = A ∧ perim (T i) = L) ∧
    Pairwise (fun i j => sides (T i) ≠ sides (T j)) := by
  sorry

end OMA.S_mo_461054
