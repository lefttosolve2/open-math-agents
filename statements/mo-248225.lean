import Mathlib

/-!
# Minimal covers instead of tilings in Maxwell Allman's problem

Source: https://mathoverflow.net/questions/248225

Consider a finite minimal cover `F` of the unit square `[0, 1]²` by closed convex polygons:
the union of `F` covers `[0, 1]²`, and removing any polygon from `F` leaves some point of
`[0, 1]²` uncovered. Suppose that every straight line in `ℝ²` intersects at most `k` polygons
of `F`.

The MathOverflow question asks whether the cardinality of `F` is bounded above by a finite
constant depending only on `k`, or whether arbitrarily large minimal covers exist for some
fixed `k`. `theorem main` states the affirmative answer: for every `k : ℕ`, there exists
`N : ℕ` such that every such minimal cover has at most `N` polygons.
-/

namespace OMA.S_mo_248225

/-- The closed unit square `[0, 1] × [0, 1]` in `ℝ × ℝ`. -/
def unitSquare : Set (ℝ × ℝ) :=
  Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1

/-- A closed convex polygon in `ℝ²`, defined as the convex hull of a finite set of points. -/
def IsConvexPolygon (P : Set (ℝ × ℝ)) : Prop :=
  ∃ V : Finset (ℝ × ℝ), P = convexHull ℝ (V : Set (ℝ × ℝ))

/-- A straight line in `ℝ²`, given as `{p | a * p.1 + b * p.2 = c}` with `(a, b) ≠ (0, 0)`. -/
def IsLine (L : Set (ℝ × ℝ)) : Prop :=
  ∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ L = {p : ℝ × ℝ | a * p.1 + b * p.2 = c}

/-- A finite family of sets `F` is a minimal cover of `S` if `F` covers `S` and no single set
can be removed from `F` without leaving a point of `S` uncovered. -/
def IsMinimalCover (S : Set (ℝ × ℝ)) (F : Finset (Set (ℝ × ℝ))) : Prop :=
  S ⊆ ⋃ P ∈ F, P ∧ ∀ P ∈ F, ¬ (S ⊆ ⋃ Q ∈ (F : Set (Set (ℝ × ℝ))) \ {P}, Q)

/-- For every `k : ℕ`, there exists an upper bound `N : ℕ` on the number of closed convex polygons
in any finite minimal cover of the unit square `[0, 1]²` such that every straight line in `ℝ²`
intersects at most `k` polygons of the cover. -/
theorem main :
    ∀ k : ℕ, ∃ N : ℕ,
      ∀ F : Finset (Set (ℝ × ℝ)),
        (∀ P ∈ F, IsConvexPolygon P) →
        IsMinimalCover unitSquare F →
        (∀ L : Set (ℝ × ℝ), IsLine L →
          ∀ G : Finset (Set (ℝ × ℝ)), G ⊆ F → (∀ P ∈ G, (L ∩ P).Nonempty) → G.card ≤ k) →
        F.card ≤ N := by
  sorry

end OMA.S_mo_248225
