import Mathlib

/-!
# Recovering planar hull segments from distances on four vertices

Source: https://mathoverflow.net/questions/235776
Credit: @kent234535

The last question asks for a test using the weighted complete graph on four
vertices at a time. This test uses the six individual lengths (singleton
length sums) and arithmetic on their numerical values. It needs neither an
embedding nor an orientation as input. A hull segment is a segment on a
supporting line of the convex hull. This includes subsegments of a flat
side if the input contains collinear points.
-/

namespace OMA.S_mo_235776

abbrev Point := ℝ × ℝ

def side (a b x : Point) : ℝ :=
  (b.1 - a.1) * (x.2 - a.2) - (b.2 - a.2) * (x.1 - a.1)

noncomputable def edgeLength (a b : Point) : ℝ :=
  Real.sqrt ((b.1 - a.1)^2 + (b.2 - a.2)^2)

def quartet (ab ac ad bc bd cd : ℝ) : ℝ :=
  2 * ab^2 * (ac^2 + ad^2 - cd^2) -
    (ab^2 + ac^2 - bc^2) * (ab^2 + ad^2 - bd^2)

def HullSegment (S : Set Point) (a b : Point) : Prop :=
  (∀ x ∈ S, 0 ≤ side a b x) ∨ (∀ x ∈ S, side a b x ≤ 0)

theorem main : ∀ (S : Set Point) (a b : Point), a ∈ S → b ∈ S → a ≠ b →
    (HullSegment S a b ↔
      ∀ c ∈ S, ∀ d ∈ S, c ≠ a → c ≠ b → d ≠ a → d ≠ b → c ≠ d →
        0 ≤ quartet (edgeLength a b) (edgeLength a c) (edgeLength a d)
          (edgeLength b c) (edgeLength b d) (edgeLength c d)) := by
  sorry

end OMA.S_mo_235776
