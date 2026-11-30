import Mathlib

/-!
# Square packing in a square

Source: https://en.wikipedia.org/wiki/Square_packing_in_a_square
Credit: @geoffreybyers

Square packing in a square asks for the maximum number of congruent unit
squares (squares of side 1) that can be packed inside a square of side
length `a`. If `a` is an integer the answer is `a^2`, but for an arbitrary
non-integer `a` the precise, or even asymptotic, amount of unfilled space is
an open question.

The unsolved problem recorded by the source is: what is the asymptotic
growth rate of wasted space for square packing in a half-integer square?

Conventions (as in the source):
- a unit square may be placed anywhere and in any orientation, i.e. it is
  the image of the axis-aligned unit square under a Euclidean isometry;
- a packing is a family of such unit squares, each contained in the big
  square, with pairwise disjoint interiors;
- `maxUnitSquaresInSquare a` is the greatest number of unit squares that
  can be packed in an `a x a` square. It is well defined: the set is
  nonempty (no squares) and bounded above, since `n` packed unit squares
  have `n` areas of 1 in disjoint interiors inside total area `a^2`, so
  `n <= a^2`;
- `wastedSpace a = a^2 - maxUnitSquaresInSquare a` is the unfilled area.

Known results framing the open problem: Roth and Vaughan proved every
packing wastes at least a constant times `sqrt(a * |a - round a|)` area, so
for half-integer `a` the wasted space is at least a constant times
`sqrt a`; the best known general upper bound is `O(a^0.6)`. `main` states
the open problem: the exact asymptotic growth rate along half-integer side
lengths is of square-root order, i.e. the wasted space is `Theta(sqrt a)`.
-/

namespace OMA.S_wp_square_packing_in_a_square

/-- The plane, with coordinates `p 0` and `p 1`. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The axis-aligned unit square `[0,1] x [0,1]` in the plane. -/
def unitSquare : Set Plane := { p | 0 ≤ p 0 ∧ p 0 ≤ 1 ∧ 0 ≤ p 1 ∧ p 1 ≤ 1 }

/-- `S` is a unit square in some position and orientation: the image of the
axis-aligned unit square under a Euclidean isometry. -/
def IsUnitSquare (S : Set Plane) : Prop :=
  ∃ (e : Plane → Plane), Isometry e ∧ e '' unitSquare = S

/-- The big square of side length `a`. -/
def bigSquare (a : ℝ) : Set Plane := { p | 0 ≤ p 0 ∧ p 0 ≤ a ∧ 0 ≤ p 1 ∧ p 1 ≤ a }

/-- `n` unit squares pack into a square of side `a`: each `s i` is a unit
square contained in the big square, and the interiors are pairwise disjoint. -/
def packsUnitSquares (a : ℝ) (n : ℕ) : Prop :=
  ∃ (s : Fin n → Set Plane),
    (∀ i, IsUnitSquare (s i) ∧ s i ⊆ bigSquare a) ∧
    ∀ i j, i ≠ j → interior (s i) ∩ interior (s j) = ∅

/-- The maximum number of unit squares that pack into a square of side `a`. -/
noncomputable def maxUnitSquaresInSquare (a : ℝ) : ℕ :=
  sSup { n : ℕ | packsUnitSquares a n }

/-- The wasted (unfilled) area when packing `maxUnitSquaresInSquare a` unit
squares into a square of side `a`. -/
noncomputable def wastedSpace (a : ℝ) : ℝ := a ^ 2 - ↑(maxUnitSquaresInSquare a)

/-- The open problem: for half-integer side lengths `a = k + 1/2`, the
wasted space has exact asymptotic growth rate `sqrt a`, i.e. there are
constants `c₁, c₂ > 0` with `c₁ * sqrt a <= wastedSpace a <= c₂ * sqrt a`
for all sufficiently large such `a`. -/
theorem main :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ᶠ a in atTop, (∃ k : ℕ, a = ↑k + (1 : ℝ) / 2) →
        c₁ * Real.sqrt a ≤ wastedSpace a ∧ wastedSpace a ≤ c₂ * Real.sqrt a := by
  sorry

end OMA.S_wp_square_packing_in_a_square
