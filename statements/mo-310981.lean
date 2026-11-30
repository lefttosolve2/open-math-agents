import Mathlib

/-!
# Clipping an unbounded Voronoi edge

Joseph O'Rourke's answer to https://mathoverflow.net/questions/310981.
An oriented hull edge has all sites on its left and its incident Delaunay
triangle has an empty circumcircle. Its dual Voronoi edge is the outward
normal ray from that circumcenter. Intersecting this ray with the four
sides of the bounding rectangle yields the frontier points on the edge.
-/

namespace OMA.S_mo_310981

abbrev Point := ℝ × ℝ

def sqDist (p q : Point) : ℝ :=
  (p.1 - q.1)^2 + (p.2 - q.2)^2

def side (a b p : Point) : ℝ :=
  (b.1 - a.1) * (p.2 - a.2) - (b.2 - a.2) * (p.1 - a.1)

def rayPoint (a b o : Point) (t : ℝ) : Point :=
  (o.1 + t * (b.2 - a.2), o.2 - t * (b.1 - a.1))

def commonEdge (S : Set Point) (a b z : Point) : Prop :=
  sqDist z a = sqDist z b ∧ ∀ p ∈ S, sqDist z a ≤ sqDist z p

def onBox (lo hi z : Point) : Prop :=
  lo.1 ≤ z.1 ∧ z.1 ≤ hi.1 ∧ lo.2 ≤ z.2 ∧ z.2 ≤ hi.2 ∧
    (z.1 = lo.1 ∨ z.1 = hi.1 ∨ z.2 = lo.2 ∨ z.2 = hi.2)

theorem main :
    ∀ (S : Set Point) (a b c o : Point), a ≠ b →
      a ∈ S → b ∈ S → c ∈ S → 0 < side a b c →
      (∀ p ∈ S, 0 ≤ side a b p) →
      commonEdge S a b o → sqDist o a = sqDist o c →
      ∀ (lo hi : Point), lo.1 < hi.1 → lo.2 < hi.2 →
        {z | commonEdge S a b z} = {z | ∃ t ≥ 0, z = rayPoint a b o t} ∧
        {z | commonEdge S a b z ∧ onBox lo hi z} =
          {z | ∃ t ≥ 0, z = rayPoint a b o t ∧ onBox lo hi (rayPoint a b o t)} := by
  sorry

end OMA.S_mo_310981
