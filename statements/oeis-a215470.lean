import Mathlib

/-!
# Primes with four prime nearest neighbors in the square spiral

Source: https://oeis.org/A215470
Credit: @stoyanov-x

Place the positive integers in the standard square spiral beginning with `1`
at the origin and then moving left, up, right, down, and onward around
successive square rings. OEIS A215470 lists the primes having four prime
neighbors among the eight cells at Chebyshev distance one.
-/

namespace OMA.S_oeis_a215470

/-- The ring number of `n` in the square spiral. Ring zero contains only `1`;
ring `r >= 1` ends at `(2r + 1)^2`. -/
noncomputable def ring (n : ℕ) : ℕ :=
  sInf {r : ℕ | n ≤ (2 * r + 1) ^ 2}

/-- Coordinates in the square spiral. The direction order on each new ring is
up the left side, right along the top, down the right side, then left along the
bottom. -/
noncomputable def spiralCoord (n : ℕ) : ℤ × ℤ :=
  let r := ring n
  if hr : r = 0 then (0, 0)
  else
    let start := (2 * r - 1) ^ 2
    let d := n - start
    if d ≤ 2 * r then
      (-(r : ℤ), -(r : ℤ) + (d : ℤ))
    else if d ≤ 4 * r then
      (-(r : ℤ) + ((d - 2 * r : ℕ) : ℤ), (r : ℤ))
    else if d ≤ 6 * r then
      ((r : ℤ), (r : ℤ) - ((d - 4 * r : ℕ) : ℤ))
    else
      ((r : ℤ) - ((d - 6 * r : ℕ) : ℤ), -(r : ℤ))

/-- Two distinct spiral cells are nearest neighbors when their coordinates
differ by at most one in each direction. -/
def areNeighbors (p q : ℕ) : Prop :=
  p ≠ q ∧
    max (Int.natAbs ((spiralCoord p).1 - (spiralCoord q).1))
      (Int.natAbs ((spiralCoord p).2 - (spiralCoord q).2)) = 1

/-- The prime cells among the eight nearest neighbors of `p`. -/
noncomputable def primeNeighborCount (p : ℕ) : ℕ :=
  {q : ℕ | 0 < q ∧ q.Prime ∧ areNeighbors p q}.ncard

/-- A prime whose square-spiral cell has exactly four prime nearest
neighbors. -/
def isTerm (p : ℕ) : Prop :=
  p.Prime ∧ primeNeighborCount p = 4

/-- **OEIS A215470 conjecture.** There are infinitely many such primes. -/
theorem main : Set.Infinite {p : ℕ | isTerm p} := by
  sorry

end OMA.S_oeis_a215470
