import Mathlib

/-!
# OEIS A374883: phi^4 as the minimal bounding-box volume of a 6-link circuit through the cube vertices

Source: https://oeis.org/A374883
Credit: Sudharsan Rajendiran

A374883 is the decimal expansion of `phi * (2 * phi + 1) = (7 + 3 * sqrt 5) / 2 = phi ^ 4`, where `phi` is
the golden ratio. The author (Marco Ripà) conjectures that this is the minimum volume of an
axis-aligned bounding box containing a minimum-link circuit joining all the vertices of the cube
`{0,1}^3`, i.e. a closed polygonal chain consisting of exactly 6 edges visiting all 8 points of
`{0,1}^3`. The entry gives a circuit attaining `phi ^ 4`.

Conventions: points of `ℝ^3` are `Fin 3 → ℝ`. A 6-link closed polygonal chain is given by its
vertices `p : Fin 6 → Fin 3 → ℝ`, with edges `segment ℝ (p i) (p (i + 1))` (addition in `Fin 6`
wraps around, closing the chain). It visits a point if the point lies on one of its edges. The
smallest axis-aligned box containing the chain is the box spanned by its vertices, whose volume is
the product over the coordinates `j` of `(max_i p i j) - (min_i p i j)`. Following the entry's own
explanation (the parenthetical i.e. clause), the minimum is taken over all such 6-edge circuits.
-/

namespace OMA.S_oeis_a374883

/-- The vertex set `{0,1}^3` of the unit cube. -/
def cubeVertices : Set (Fin 3 → ℝ) := {v | ∀ j, v j = 0 ∨ v j = 1}

/-- The closed 6-link polygonal chain with vertices `p 0, ..., p 5` passes through every vertex of the
unit cube. -/
def VisitsCube (p : Fin 6 → Fin 3 → ℝ) : Prop :=
  ∀ v ∈ cubeVertices, ∃ i : Fin 6, v ∈ segment ℝ (p i) (p (i + 1))

/-- Volume of the smallest axis-aligned box containing the chain with vertices `p`. -/
noncomputable def boxVolume (p : Fin 6 → Fin 3 → ℝ) : ℝ :=
  ∏ j : Fin 3, ((⨆ i, p i j) - (⨅ i, p i j))

theorem main :
    IsLeast {V : ℝ | ∃ p : Fin 6 → Fin 3 → ℝ, VisitsCube p ∧ V = boxVolume p}
      (Real.goldenRatio ^ 4) := by
  sorry

end OMA.S_oeis_a374883
