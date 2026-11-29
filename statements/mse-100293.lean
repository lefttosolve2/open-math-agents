import Mathlib

/-!
# Tiling with polyominos

Source: https://math.stackexchange.com/questions/100293/tiling-with-polyominos
Credit: @huddster2000

The question: prove or disprove that if a polyomino tiles the plane, then it can also perfectly
tile (exactly cover) some larger polyomino which itself tiles the plane. A polyomino is a finite
set of unit squares connected side to side; rotations are allowed when tiling, and tiles must be
disjoint. We state the affirmative direction.

Conventions:
* A unit square is identified with its lower-left corner, a point of `ℤ × ℤ`; two squares are
  connected side to side when their corners are at taxicab distance `1`.
* A copy of a polyomino `P` is its image under a rotation by a multiple of 90 degrees followed by a
  translation by an integer vector. Reflections are not allowed (the source allows rotations).
  Placements are lattice-aligned, the standard convention for polyomino tilings.
* A set `S` of squares is perfectly tiled by `P` when it is the disjoint union of a family of
  copies of `P`; tiling the plane means perfectly tiling all of `ℤ × ℤ`.
* Larger means having strictly more squares.
-/

namespace OMA.S_mse_100293

/-- Unit squares, indexed by their lower-left corners. -/
abbrev Cell := ℤ × ℤ

/-- Two squares share a side. -/
def Adj (c d : Cell) : Prop := |c.1 - d.1| + |c.2 - d.2| = 1

/-- A polyomino: a finite nonempty set of squares, connected side to side. -/
def IsPolyomino (P : Finset Cell) : Prop :=
  P.Nonempty ∧ ∀ c ∈ P, ∀ d ∈ P,
    Relation.ReflTransGen (fun x y : Cell => x ∈ P ∧ y ∈ P ∧ Adj x y) c d

/-- Rotation by 90 degrees about the origin, applied `k` times. -/
def rot : ℕ → Cell → Cell
  | 0, c => c
  | k + 1, c => ((-(rot k c).2, (rot k c).1) : Cell)

/-- The copy of `P` rotated `k` quarter turns and translated by `v`. -/
def copy (P : Finset Cell) (k : ℕ) (v : Cell) : Set Cell :=
  {c | ∃ p ∈ P, c = rot k p + v}

/-- `S` is perfectly tiled by copies of `P`: a disjoint family of copies whose union is `S`. -/
def TilesSet (P : Finset Cell) (S : Set Cell) : Prop :=
  ∃ (ι : Type) (k : ι → ℕ) (v : ι → Cell),
    (∀ i j, i ≠ j → Disjoint (copy P (k i) (v i)) (copy P (k j) (v j))) ∧
      (⋃ i, copy P (k i) (v i)) = S

/-- `P` tiles the plane. -/
def TilesPlane (P : Finset Cell) : Prop := TilesSet P Set.univ

/-- If a polyomino tiles the plane, it perfectly tiles some larger polyomino that also tiles the
plane. -/
theorem main : ∀ P : Finset Cell, IsPolyomino P → TilesPlane P →
    ∃ Q : Finset Cell, IsPolyomino Q ∧ P.card < Q.card ∧ TilesSet P (Q : Set Cell) ∧
      TilesPlane Q := by
  sorry

end OMA.S_mse_100293
