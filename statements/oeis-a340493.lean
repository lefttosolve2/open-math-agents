import Mathlib

/-!
# A340493: Sequence whose partial sums give A340492.

Source: https://oeis.org/A340493
Credit: @bufoproover

Conjecture: For every n ≥ 1, a(n) is the size of the n-th section of the
table of correspondence between divisors and partitions. The size counts
all cells in the section, including blank cells. ([oeis.org](https://oeis.org/A340493))

Write p(k) for the number of integer partitions of k, with the empty
partition counted at k = 0. The sequence starts at a(1) = 1. For n ≥ 2,
a(n) is the first difference of A340492, whose n-th term is p(n) times
the sum of p(k) over 0 ≤ k < n. ([oeis.org](https://oeis.org/A340493/internal))

At stage n the rows are partitions of n. A column is indexed by a
partition λ of k with 0 ≤ k < n, and represents the integer m = n − k.
In that column a positive divisor d of m goes in the row obtained by
adjoining m/d copies of d to λ. A cell with no such divisor is blank.
This indexes the columns separately even when they represent the same
integer. ([oeis.org](https://oeis.org/A340492/internal))

The rectangles share a corner. Row and column coordinates start at zero;
their ordering within each rectangle does not affect the count. The
n-th section consists of the positions in the stage n rectangle that
are not in the stage n − 1 rectangle, regardless of the entries at those
positions. The stage zero rectangle is empty. ([oeis.org](https://oeis.org/A340493))
-/

namespace OMA.S_oeis_a340493

noncomputable def partitionNumber (n : ℕ) : ℕ :=
  Fintype.card (Nat.Partition n)

noncomputable def a340492 (n : ℕ) : ℕ :=
  partitionNumber n * (Finset.range n).sum partitionNumber

noncomputable def a340493 (n : ℕ) : ℕ :=
  if n = 1 then 1 else a340492 n - a340492 (n - 1)

abbrev Column (n : ℕ) :=
  Σ k : Fin n, Nat.Partition k.val

def cellDivisors {n : ℕ} (row : Nat.Partition n) (col : Column n) : Finset ℕ :=
  let m := n - col.1.val
  (Nat.divisors m).filter fun d =>
    row.parts = col.2.parts + Multiset.replicate (m / d) d

noncomputable def tableRectangle (n : ℕ) : Finset ((ℕ × ℕ) × Finset ℕ) :=
  let rowIndex := Fintype.equivFin (Nat.Partition n)
  let colIndex := Fintype.equivFin (Column n)
  (Finset.univ : Finset (Nat.Partition n × Column n)).image fun rc =>
    (((rowIndex rc.1).val, (colIndex rc.2).val), cellDivisors rc.1 rc.2)

noncomputable def sectionCells (n : ℕ) : Finset ((ℕ × ℕ) × Finset ℕ) :=
  (tableRectangle n).filter fun cell =>
    cell.1 ∉ (tableRectangle (n - 1)).image Prod.fst

theorem main : ∀ n : ℕ, 1 ≤ n → a340493 n = (sectionCells n).card := by
  sorry

end OMA.S_oeis_a340493
