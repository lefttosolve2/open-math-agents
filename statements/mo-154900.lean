import Mathlib

/-!
# Convex polyhedra jammed in $k$ disjoint holes

Source: https://mathoverflow.net/questions/154900
Credit: @SirMacke

The source (J. O'Rourke) scales a convex polyhedron `P ⊂ ℝ³` to have minimal circumscribed
sphere of radius `1`. A *truncation* (hole) is the intersection of `P` with a halfspace
`H = {x | c < ⟪u, x⟫}`, `u` a unit vector; its *depth* is the maximal distance from the plane
`⟪u, x⟫ = c` to the points of `P` cut off, i.e. `max_{p ∈ P} ⟪u, p⟫ - c`. The `k` holes may
not overlap: the open disks they cut out of the surface of `P`,
`{x ∈ ∂P | c < ⟪u, x⟫}`, must be pairwise disjoint. Then
`d(P, k)` is the largest `d` such that `k` such holes exist, each of depth at least `d`.

The general question "what is `d(P, k)`?" has no closed form; the source works out the
example of the cube `C` inscribed in the unit sphere (corner coordinates `±1/√3`), states
that `d = 1` is achieved for `k = 2`, and computes (with the caveat "if I've computed
correctly") `d(C, 8) = 2/(3√3) ≈ 0.38` from the cuboctahedral truncation.

`main` states the values of `d(C, 2)` and `d(C, 8)` for this cube, together with the
normalisation (the minimal enclosing ball of `C` has radius `1`). For `k = 8` the correct
value is `1/3`, not `2/(3√3)`: the cuboctahedral truncation cuts each corner at distance
`(1/√3)/√3 = 1/3` from the plane through the three adjacent edge midpoints. `d(C, 2) = 1`
and `d(C, 8) = 1/3` are stated as maxima (`IsGreatest`), i.e. attained and optimal.

* `cube` is the closed solid cube `{x | ∀ i, |x i| ≤ 1/√3}` in Euclidean `ℝ³`.
* `cap P u c` is the open surface disk `{x ∈ frontier P | c < ⟪u, x⟫}` cut by the plane.
* `Packs P k d`: there are `k` holes (unit normals `u i`, levels `c i`), each of depth at
  least `d` (some point `p ∈ P` with `d ≤ ⟪u i, p⟫ - c i`), with pairwise disjoint caps.
-/

namespace OMA.S_mo_154900

open scoped RealInnerProductSpace

/-- Euclidean three-space. -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- The solid cube with corners `(±1/√3, ±1/√3, ±1/√3)`, inscribed in the unit sphere. -/
def cube : Set Space := {x | ∀ i, |x i| ≤ 1 / Real.sqrt 3}

/-- The open disk cut out of the surface of `P` by the halfspace `c < ⟪u, x⟫`. -/
def cap (P : Set Space) (u : Space) (c : ℝ) : Set Space :=
  {x | x ∈ frontier P ∧ c < ⟪u, x⟫}

/-- `P` can be jammed into `k` non-overlapping holes, each of depth at least `d`. -/
def Packs (P : Set Space) (k : ℕ) (d : ℝ) : Prop :=
  ∃ (u : Fin k → Space) (c : Fin k → ℝ),
    (∀ i, ‖u i‖ = 1 ∧ ∃ p ∈ P, d ≤ ⟪u i, p⟫ - c i) ∧
    Pairwise fun i j => Disjoint (cap P (u i) (c i)) (cap P (u j) (c j))

theorem main :
    IsLeast {R : ℝ | ∃ center : Space, cube ⊆ Metric.closedBall center R} 1 ∧
    IsGreatest {d : ℝ | Packs cube 2 d} 1 ∧
    IsGreatest {d : ℝ | Packs cube 8 d} (1 / 3) := by
  sorry

end OMA.S_mo_154900
