import Mathlib

/-!
# A160720: Outward 2D cellular automaton on the square grid

Source: https://oeis.org/A160720
-- Credit: @julianibarz

Statement:
Omar E. Pol conjectured on Jan 19 2016 that a(n) = 1 + 4*(A266532(n) - 1)/3
for n >= 1. N. J. A. Sloane confirmed the formula on Jan 23 2016.

Conventions:
- Both sequences have OEIS offset 0,3. Stage 0 is empty and stage 1 seeds the origin.
- A160720 counts all ON cells at stage n. The four neighbors of (x, y) are
  (x +- 1, y +- 1). ON cells stay ON. An OFF cell turns ON when exactly one ON
  neighbor from the preceding stage is no farther from the origin, as measured by
  squared Euclidean distance in the OEIS Maple code.
- A266532 counts all Y-toothpicks present after stage n in the outward version of
  A160120. Use triangular lattice coordinates with unit directions (1, 0), (0, 1),
  and (-1, -1) at 120 degrees to one another. A new toothpick is centered at an
  unoccupied endpoint reached by exactly one existing toothpick in an outward
  direction. Here an outward step increases the directed distance from the origin,
  which excludes the endpoint uniquely closest to the origin when there is one.
- The identity is stated over the rationals so division by 3 is exact.
-/

namespace OMA.S_oeis_a160720

/-- The four diagonal neighbors of a vertex on the square grid Z^2. -/
def diagNeighbors (p : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  {(p.1 - 1, p.2 - 1), (p.1 - 1, p.2 + 1), (p.1 + 1, p.2 - 1), (p.1 + 1, p.2 + 1)}

/-- Squared Euclidean distance from the origin on Z^2. -/
def sqDist (p : ℤ × ℤ) : ℤ :=
  p.1 * p.1 + p.2 * p.2

/-- One transition step of the A160720 cellular automaton. -/
def nextA160720 (s : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) :=
  s ∪ (s.biUnion diagNeighbors).filter fun p =>
    p ∉ s ∧ ((diagNeighbors p).filter fun q => sqDist q ≤ sqDist p ∧ q ∈ s).card = 1

/-- Set of ON cells at stage n in A160720. -/
def stageA160720 : ℕ → Finset (ℤ × ℤ)
  | 0 => ∅
  | 1 => {(0, 0)}
  | n + 2 => nextA160720 (stageA160720 (n + 1))

/-- OEIS A160720: number of ON cells at stage n. -/
def a160720 (n : ℕ) : ℕ :=
  (stageA160720 n).card

/-- The three endpoints of a Y-toothpick centered at p on the triangular lattice. -/
def yEndpoints (p : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  {(p.1 + 1, p.2), (p.1, p.2 + 1), (p.1 - 1, p.2 - 1)}

/-- The three candidate Y-toothpick centers having an endpoint at q. -/
def yParents (q : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  {(q.1 - 1, q.2), (q.1, q.2 - 1), (q.1 + 1, q.2 + 1)}

/-- Directed triangular distance from the origin along e1 = (1, 0), e2 = (0, 1), e3 = (-1, -1). -/
def triDist (p : ℤ × ℤ) : ℤ :=
  p.1 + p.2 - 3 * min (min p.1 p.2) 0

/-- One transition step of the outward Y-toothpick cellular automaton A266532. -/
def nextA266532 (s : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) :=
  s ∪ (s.biUnion yEndpoints).filter fun q =>
    q ∉ s ∧ ((yParents q).filter fun p => triDist p < triDist q ∧ p ∈ s).card = 1

/-- Set of Y-toothpick centers after stage n in A266532. -/
def stageA266532 : ℕ → Finset (ℤ × ℤ)
  | 0 => ∅
  | 1 => {(0, 0)}
  | n + 2 => nextA266532 (stageA266532 (n + 1))

/-- OEIS A266532: total number of Y-toothpicks after stage n in the outward version of A160120. -/
def a266532 (n : ℕ) : ℕ :=
  (stageA266532 n).card

theorem main : ∀ n : ℕ, 1 ≤ n →
    (a160720 n : ℚ) = 1 + 4 * ((a266532 n : ℚ) - 1) / 3 := by
  sorry

end OMA.S_oeis_a160720
