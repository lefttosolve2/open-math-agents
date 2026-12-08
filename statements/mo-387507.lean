import Mathlib

/-!
# Inscribed triangles of maximal area versus maximal perimeter in an ellipse
Source: https://mathoverflow.net/questions/387507
The asker wonders whether, for a convex closed curve C and a number n of points on it, the
configurations maximizing the area of the convex hull and those maximizing its perimeter can be
disjoint.  Claim (n = 3, C an ellipse x^2/a^2 + y^2/b^2 = 1 with 0 < b < a): maximizers of the
triangle area and maximizers of the triangle perimeter both exist (compactness), and no triple of
points on the ellipse is a maximizer of both.  The area of the triangle spanned by three points
is the shoelace formula, the perimeter is the sum of the three Euclidean side lengths.
-/

namespace OMA.S_mo_387507

/-- the ellipse x^2/a^2 + y^2/b^2 = 1 -/
def onE (a b : ℝ) (q : ℝ × ℝ) : Prop := q.1 ^ 2 / a ^ 2 + q.2 ^ 2 / b ^ 2 = 1

/-- triples of points on the ellipse -/
def triples (a b : ℝ) : Set (Fin 3 → ℝ × ℝ) := {p | ∀ i, onE a b (p i)}

/-- area of the triangle with vertices p 0, p 1, p 2 (shoelace formula) -/
noncomputable def area (p : Fin 3 → ℝ × ℝ) : ℝ :=
  |((p 1).1 - (p 0).1) * ((p 2).2 - (p 0).2) - ((p 2).1 - (p 0).1) * ((p 1).2 - (p 0).2)| / 2

/-- Euclidean distance -/
noncomputable def d (u v : ℝ × ℝ) : ℝ := Real.sqrt ((u.1 - v.1) ^ 2 + (u.2 - v.2) ^ 2)

/-- perimeter of the triangle with vertices p 0, p 1, p 2 -/
noncomputable def perim (p : Fin 3 → ℝ × ℝ) : ℝ := d (p 0) (p 1) + d (p 1) (p 2) + d (p 2) (p 0)

theorem main : ∃ a b : ℝ, 0 < b ∧ b < a ∧
    (∃ p ∈ triples a b, IsMaxOn area (triples a b) p) ∧
    (∃ p ∈ triples a b, IsMaxOn perim (triples a b) p) ∧
    ∀ p ∈ triples a b, IsMaxOn area (triples a b) p → ¬ IsMaxOn perim (triples a b) p := by
  sorry

end OMA.S_mo_387507
