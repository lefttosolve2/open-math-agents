import Mathlib

/-!
# Given an n, which unit area planar convex region has the smallest maximal area inscribed n-gon?

Source: https://mathoverflow.net/questions/491140
Credit: @zhoubobby

Question, as the source states it. Basic version: consider a unit area planar convex region `C`
and its maximal area inscribed triangle `T(C)`. Which shape of unit area `C` minimizes the area
of `T(C)`? General version: replace triangle by `n`-gon; for each value of `n`, ask for the shape
of the unit area `C` that has the smallest max-area inscribed `n`-gon.

`main` states the answer for the basic and the general version together: for every `n ≥ 3`, a
unit area planar convex region minimizes the area of its largest inscribed `n`-gon if and only if
it is an ellipse (a filled ellipse: the image of the closed unit disk under an affine bijection
of the plane). This is the classical answer (Blaschke 1917 for triangles, Sas 1939 for
`n`-gons); the statement here is the translation, not a proof.

Conventions.
* The plane is `ℝ × ℝ` and area is Lebesgue measure `volume` (the product measure).
* A planar convex region is a compact convex set with nonempty interior (`IsConvexRegion`).
  Taking the closed region loses nothing: the closure of a bounded convex set with nonempty
  interior has the same area and the same supremum of inscribed polygon areas.
* An inscribed `n`-gon is the convex hull of `n` points of `C` (`p : Fin n → ℝ × ℝ`, all
  `p i ∈ C`). Degenerate choices (repeated or non-extreme points) are allowed; they never beat a
  genuine `n`-gon, so the maximum `maxInscribedArea n C` (a supremum, attained by compactness)
  is the area of the maximal area inscribed `n`-gon `T(C)` of the source.
* The minimizing shapes are compared among unit area regions only, as in the source.
* Omitted: the inside out version (given a convex `n`-gon, the largest convex region in which it
  is the largest inscribed `n`-gon) and the perimeter analogues, which the source mentions as
  further questions without stating them precisely.
-/

namespace OMA.S_mo_491140

open MeasureTheory

/-- A planar convex region: a compact convex set with nonempty interior. -/
def IsConvexRegion (C : Set (ℝ × ℝ)) : Prop :=
  Convex ℝ C ∧ IsCompact C ∧ (interior C).Nonempty

/-- The closed unit disk `x² + y² ≤ 1`. -/
def unitDisk : Set (ℝ × ℝ) := {p | p.1 ^ 2 + p.2 ^ 2 ≤ 1}

/-- A filled ellipse: the image of the closed unit disk under an affine bijection of the plane. -/
def IsEllipse (C : Set (ℝ × ℝ)) : Prop :=
  ∃ e : (ℝ × ℝ) ≃ᵃ[ℝ] (ℝ × ℝ), C = e '' unitDisk

/-- The largest area of an `n`-gon inscribed in `C`: the supremum of the areas of the convex
hulls of `n` points of `C`. -/
noncomputable def maxInscribedArea (n : ℕ) (C : Set (ℝ × ℝ)) : ℝ :=
  sSup ((fun p : Fin n → ℝ × ℝ => (volume (convexHull ℝ (Set.range p))).toReal) ''
    {p | ∀ i, p i ∈ C})

theorem main :
    ∀ n : ℕ, 3 ≤ n → ∀ C : Set (ℝ × ℝ), IsConvexRegion C → volume C = 1 →
      ((∀ D : Set (ℝ × ℝ), IsConvexRegion D → volume D = 1 →
          maxInscribedArea n C ≤ maxInscribedArea n D) ↔ IsEllipse C) := by
  sorry

end OMA.S_mo_491140
