import Mathlib

/- Geometric definitions from the Open Math Agents statement by @Robertboy18.
This edition extracts the definitions. See third-party/left-to-solve for notices. -/
namespace OMA.S_oeis_a290653

/-- The Euclidean plane. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- `T` is a closed equilateral triangle with side length `s > 0`. -/
def IsEquilateralTriangle (s : ℝ) (T : Set Plane) : Prop :=
  0 < s ∧ ∃ p q r : Plane, dist p q = s ∧ dist q r = s ∧ dist r p = s ∧
    T = convexHull ℝ {p, q, r}

/-- Some equilateral triangle `S` has a perfect dissection into `n` equilateral triangles
`T 0, ..., T (n - 1)` with integer sides: their union is `S`, their interiors are pairwise
disjoint, and no `T j` is a translate of a different `T i`. -/
def HasPerfectDissection (n : ℕ) : Prop :=
  ∃ (L : ℝ) (S : Set Plane) (side : Fin n → ℕ) (T : Fin n → Set Plane),
    IsEquilateralTriangle L S ∧
    (∀ i, IsEquilateralTriangle (side i : ℝ) (T i)) ∧
    (⋃ i, T i) = S ∧
    (∀ i j, i ≠ j → Disjoint (interior (T i)) (interior (T j))) ∧
    (∀ i j, i ≠ j → ∀ v : Plane, T j ≠ (fun x => x + v) '' T i)

end OMA.S_oeis_a290653
