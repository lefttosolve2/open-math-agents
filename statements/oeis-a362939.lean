import Mathlib

/-!
# A362939: a(n) = minimum number of pieces needed to dissect a regular n-sided polygon into a rectangle (conjectured).

Source: https://oeis.org/A362939
Credit: @SirMacke

The OEIS entry (offset 3) lists the conjectured values
a(3..16) = 2, 1, 4, 3, 5, 4, 7, 4, 9, 5, 10, 7, 10, 9
and keeps the sequence "in the hope that someone will establish the truth of some of the conjectured
values". These are the upper bounds `r(n) ≤ ...` of Table 1 of N. J. A. Sloane and G. A. Theobald,
*On Dissecting Polygons into Rectangles*, https://arxiv.org/abs/2309.14866. The statement below is
the conjecture that every listed value is the true minimum. It is one conjunction over n = 3..16,
so it is false if a single listed value can be improved. According to the paper only r(3) = 2 and
r(4) = 1 are known to be exact.

Conventions, following the comments of the OEIS entry and Section 1 of the paper:
* "The dimensions of the rectangle can be anything you want, as long as it is a rectangle": the
  target is `[0, w] × [0, h]` for arbitrary `w, h > 0` (equal area is forced by the dissection, and
  its position does not matter because each piece carries its own isometry).
* "Turning over is allowed": each piece moves by an arbitrary isometry of the plane (`P ≃ᵢ P`),
  reflections included.
* "The pieces must be bounded by simple curves" / "the cuts must be along simple plane curves":
  cuts may be curved (Section 13 of the paper insists on this). A piece is a compact region that is
  the closure of its interior, whose interior is connected (it is one piece), and whose boundary is
  a union of finitely many simple arcs (injective continuous images of `[0, 1]`). This is the same
  reading as the merged statement of the sister sequence A362938, which comes from the same paper
  with the same rules. The source gives no more precise definition; in particular it does not say
  whether a piece may surround another one, and this reading does not forbid it.
* "The pieces must not overlap, there can be no holes" (Remark 1.1 of the paper): the pieces cover
  the polygon exactly and have pairwise disjoint interiors, and the moved pieces cover the rectangle
  exactly and have pairwise disjoint interiors.
* The regular n-gon is inscribed in the unit circle; its size and position do not matter, since the
  rectangle is arbitrary.
* "Minimum" is stated with `IsLeast`: the listed value is attained and no smaller number of pieces
  works.
-/

namespace OMA.S_oeis_a362939

/-- The Euclidean plane. -/
abbrev P := EuclideanSpace ℝ (Fin 2)

/-- Vertex `j` of the regular `n`-gon inscribed in the unit circle. -/
noncomputable def vertex (n j : ℕ) : P :=
  !₂[Real.cos (2 * Real.pi * j / n), Real.sin (2 * Real.pi * j / n)]

/-- The closed regular `n`-gon inscribed in the unit circle. -/
noncomputable def regularPolygon (n : ℕ) : Set P :=
  convexHull ℝ (Set.range fun j : Fin n => vertex n j)

/-- The closed rectangle `[0, w] × [0, h]`. -/
def rectangle (w h : ℝ) : Set P :=
  {x | 0 ≤ x 0 ∧ x 0 ≤ w ∧ 0 ≤ x 1 ∧ x 1 ≤ h}

/-- A piece: a compact region with connected interior, equal to the closure of its interior, whose
boundary consists of finitely many simple arcs. -/
def IsPiece (S : Set P) : Prop :=
  IsCompact S ∧ IsConnected (interior S) ∧ closure (interior S) = S ∧
    ∃ (m : ℕ) (arc : Fin m → Set.Icc (0 : ℝ) 1 → P),
      (∀ i, Continuous (arc i) ∧ Function.Injective (arc i)) ∧
      frontier S = ⋃ i, Set.range (arc i)

/-- `A` can be cut into `k` pieces that, moved by isometries (turning over allowed), reassemble
into `B`, the pieces overlapping only along their boundaries on both sides. -/
def DissectsInto (A B : Set P) (k : ℕ) : Prop :=
  ∃ (piece : Fin k → Set P) (g : Fin k → P ≃ᵢ P),
    (∀ i, IsPiece (piece i)) ∧
    (⋃ i, piece i) = A ∧
    (Pairwise fun i j => Disjoint (interior (piece i)) (interior (piece j))) ∧
    (⋃ i, g i '' piece i) = B ∧
    (Pairwise fun i j => Disjoint (interior (g i '' piece i)) (interior (g j '' piece j)))

/-- The regular `n`-gon can be dissected into some rectangle using `k` pieces. -/
def Feasible (n k : ℕ) : Prop :=
  ∃ w h : ℝ, 0 < w ∧ 0 < h ∧ DissectsInto (regularPolygon n) (rectangle w h) k

/-- The conjectured values a(3), ..., a(16) listed in the OEIS entry. -/
def conjectured : Fin 14 → ℕ :=
  ![2, 1, 4, 3, 5, 4, 7, 4, 9, 5, 10, 7, 10, 9]

/-- Every value listed in A362939 is the minimum number of pieces needed to dissect the regular
`n`-gon into a rectangle, for `n = 3, ..., 16`. -/
theorem main : ∀ i : Fin 14, IsLeast {k : ℕ | Feasible (i + 3) k} (conjectured i) := by
  sorry

end OMA.S_oeis_a362939
