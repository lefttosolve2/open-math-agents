import Mathlib

/-!
# The vertex sum of a lattice convex quadrilateral

Source: https://mathoverflow.net/questions/303825

Question (MathOverflow 303825, 2018). Let `x_1, x_2, x_3, x_4 ∈ ℤ^2_{≥0}` be the vertices of a
convex quadrilateral and `x = x_1 + x_2 + x_3 + x_4`. Is it always possible to write `x` as a
nonnegative integer combination of at most three integer points lying inside or on the edges of
the quadrilateral?

`main` states the positive answer (given in a comment on the question): there are three
integer points of the closed quadrilateral and nonnegative integers `c_1, c_2, c_3` with
`x = c_1 y_1 + c_2 y_2 + c_3 y_3`.

Conventions:
* Integer points are elements of `ℤ × ℤ`; `toR` views them in `ℝ × ℝ`.
* The closed quadrilateral is the convex hull of its four vertices.
* Four points `v 0, v 1, v 2, v 3`, listed in cyclic order, are the vertices of a convex
  (possibly degenerate) quadrilateral exactly when its diagonals `[v 0, v 2]` and `[v 1, v 3]`
  meet; this is `ConvexQuad`. The given points form a convex quadrilateral when some ordering
  of them satisfies `ConvexQuad`.
-/

namespace OMA.S_mo_303825

/-- An integer point viewed in `ℝ × ℝ`. -/
def toR (p : ℤ × ℤ) : ℝ × ℝ := ((p.1 : ℝ), (p.2 : ℝ))

/-- `v 0, v 1, v 2, v 3`, in this cyclic order, are the vertices of a convex quadrilateral:
the diagonals `[v 0, v 2]` and `[v 1, v 3]` meet. -/
def ConvexQuad (v : Fin 4 → ℝ × ℝ) : Prop :=
  ∃ s t : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ 0 ≤ t ∧ t ≤ 1 ∧
    (1 - s) • v 0 + s • v 2 = (1 - t) • v 1 + t • v 3

/-- The sum of the vertices of a convex quadrilateral with vertices in `ℤ^2_{≥0}` is a
nonnegative integer combination of three integer points of the closed quadrilateral. -/
theorem main :
    ∀ x : Fin 4 → ℤ × ℤ, (∀ i, 0 ≤ (x i).1 ∧ 0 ≤ (x i).2) →
      (∃ σ : Equiv.Perm (Fin 4), ConvexQuad (fun i => toR (x (σ i)))) →
      ∃ (y : Fin 3 → ℤ × ℤ) (c : Fin 3 → ℕ),
        (∀ j, toR (y j) ∈ convexHull ℝ (Set.range (fun i => toR (x i)))) ∧
        ∑ i, x i = ∑ j, c j • y j := by
  sorry

end OMA.S_mo_303825
