import Mathlib

/-!
# A365440: Square array read by upward antidiagonals

Source: https://oeis.org/A365440
Credit: @bufoproover

For n, k ≥ 1, T(n,k) is the n-th positive integer j in increasing order
whose symmetric representation of σ(j) consists of exactly two parts,
each a polygon of width 1 with 2^(k+1) sides. The upward antidiagonals are
read in increasing order of n+k, and in increasing order of k within
each antidiagonal. ([oeis.org](https://oeis.org/A365440/internal))

1. For every k ≥ 1, column k lists exactly the positive row numbers of
   A364639 whose row is [1, A036563(k+1) zeros, -1, 1], possibly followed
   by further zeros. The index k is the same one-based column index as
   in T, and A036563(k+1) = 2^(k+1) - 3 on this range.
2. Every column is a subsequence of A246955, the increasing list of
   positive integers whose symmetric representation has exactly two
   parts, both of width 1. A subsequence uses strictly increasing indices.
3. The sequence read by upward antidiagonals has infinitely many entries,
   counting occupied positions rather than requiring each column to be
   infinite. ([oeis.org](https://oeis.org/A365440))

Row j of A235791 has entries in columns i ≥ 1 with i(i+1)/2 ≤ j;
column i starts at that triangular number and repeats each positive
integer i times. Missing entries are zero when taking differences.
Taking consecutive column differences gives A237591. Row j of A364639
takes the difference of rows j and j-1 of A237591, using the length
of row j. In the row pattern, zero additional trailing terms are allowed.
([oeis.org](https://oeis.org/A235791/internal))

The path for j uses the run lengths of row j of A237591 followed by
their reverse. Starting at (j,0), runs alternate north and west.
The symmetric representation is the region inside this path and
outside the path for j-1. The inner path is extended along the axes
so that the two step lists have common endpoints. A diagonal cut after
t steps has width given by the difference in north-step counts, in
units of a unit-square diagonal. Parts are the maximal runs of
positive-width cuts, so contact only at a vertex does not join parts.
A part has width 1 if all its positive-width cuts have width 1.
Its sides are the maximal straight boundary segments: the side count
is the number of turns internal to the two bounding path pieces plus
two for the common endpoints. ([oeis.org](https://oeis.org/A237593))
-/

namespace OMA.S_oeis_a365440

def rowLength (j : ℕ) : ℕ :=
  (Nat.sqrt (8 * j + 1) - 1) / 2

def a235791 (j i : ℕ) : ℕ :=
  let start := i * (i + 1) / 2
  if i = 0 ∨ j < start then 0 else (j - start) / i + 1

def a237591 (j i : ℕ) : ℕ :=
  a235791 j i - a235791 j (i + 1)

def rowA364639 (j : ℕ) : List ℤ :=
  (List.range' 1 (rowLength j)).map fun i =>
    (a237591 j i : ℤ) - (a237591 (j - 1) i : ℤ)

def rowPattern (k j : ℕ) : Prop :=
  ∃ z : ℕ, rowA364639 j =
    ([1] : List ℤ) ++ List.replicate (2 ^ (k + 1) - 3) 0 ++
      [-1, 1] ++ List.replicate z 0

def pathSteps (j : ℕ) : List Bool :=
  let half := (List.range' 1 (rowLength j)).map (a237591 j)
  let runs := half ++ half.reverse
  runs.zipIdx.flatMap fun p => List.replicate p.1 (p.2 % 2 == 0)

def innerSteps (j : ℕ) : List Bool :=
  [false] ++ pathSteps (j - 1) ++ [true]

def diagonalWidth (j t : ℕ) : ℕ :=
  ((pathSteps j).take t).count true - ((innerSteps j).take t).count true

def interiorTurns (steps : List Bool) (a b : ℕ) : ℕ :=
  ((Finset.Ioo a b).filter (fun t => steps[t - 1]? ≠ steps[t]?)).card

def sideCount (j a b : ℕ) : ℕ :=
  interiorTurns (pathSteps j) a b + interiorTurns (innerSteps j) a b + 2

def twoWidthOneParts (j : ℕ) (p : ℕ → ℕ → Prop) : Prop :=
  1 ≤ j ∧ ∃ a b c d : ℕ,
    a + 1 < b ∧ b ≤ c ∧ c + 1 < d ∧ d ≤ 2 * j ∧
    (∀ t : ℕ, t ≤ 2 * j → diagonalWidth j t =
      (if (a < t ∧ t < b) ∨ (c < t ∧ t < d) then 1 else 0)) ∧
    p a b ∧ p c d

def inColumn (k j : ℕ) : Prop :=
  twoWidthOneParts j (fun a b => sideCount j a b = 2 ^ (k + 1))

def inA246955 (j : ℕ) : Prop :=
  twoWidthOneParts j (fun _ _ => True)

noncomputable def isNth (p : ℕ → Prop) (n j : ℕ) : Prop := by
  classical
  exact 1 ≤ n ∧ p j ∧ Nat.count p j = n - 1

def isEntry (n k j : ℕ) : Prop :=
  1 ≤ k ∧ isNth (inColumn k) n j

def columnIsSubsequence (k : ℕ) : Prop :=
  let Rows := {n : ℕ // ∃ j : ℕ, isEntry n k j}
  ∃ f : Rows → ℕ, StrictMono f ∧
    ∀ (n : Rows) (j : ℕ), isEntry n.val k j → isNth inA246955 (f n) j

theorem main :
    (∀ k j : ℕ, 1 ≤ k → 1 ≤ j →
      ((∃ n : ℕ, isEntry n k j) ↔ rowPattern k j)) ∧
    (∀ k : ℕ, 1 ≤ k → columnIsSubsequence k) ∧
    Set.Infinite {p : ℕ × ℕ | ∃ j : ℕ, isEntry p.1 p.2 j} := by
  sorry

end OMA.S_oeis_a365440
