import Mathlib

/-!
# A200650: Number of 0's in Stolarsky representation of n.

Source: https://oeis.org/A200650
Credit: @kristianstoyl

## Problem statement

The OEIS entry A200650 (Casey Mongoven, Nov 19 2011; offset 1) is the number of 0's in the Stolarsky
representation of `n`. Its comment reads:

> Conjecture: a(n) is one less than the length of row n-1 of A385817. To obtain it, first take
> maximal run lengths of binary indices of each nonnegative integer (giving A245563), then remove
> all duplicate rows (giving A385817), and finally take the length of each remaining row and
> subtract 1. For sum instead of length we appear to have A200648. For anti-runs instead of runs
> we appear to have A341259 = A200649-1. - Gus Wiseman, Jul 21 2025

The statement below is the conjecture proper (the first two sentences). The last two sentences are
side remarks about other sequences ("we appear to have"); the analogous anti-run statements are the
conjectures of A200648 and A200649, which are stated and proved separately in this repository.

The Stolarsky representation is the one computed by the program of the entry (Amiram Eldar,
Jul 07 2023), with `phi` the golden ratio:

    stol(1) = [],
    stol(n) = stol(floor(n/phi^2) + 1) ++ [0]   if n != round(round(n/phi)*phi),
    stol(n) = stol(round(n/phi)) ++ [1]         otherwise,

and `a(n) = if n == 1 then 1 else count(stol(n), 0)`.

A385817 (Gus Wiseman; rows numbered from 0, row 0 empty): "Irregular triangle read by rows listing
the lengths of maximal runs (sequences of consecutive elements increasing by 1) of binary indices,
duplicate rows removed." "A binary index of n is any position of a 1 in its reversed binary
expansion." "This is the triangle A245563, except all duplicates after the first instance of each
composition are removed. It lists all compositions in order of their first appearance as a row of
A245563." Its Mathematica program is
`DeleteDuplicates[Table[Length/@Split[Join@@Position[Reverse[IntegerDigits[n,2]],1],#2==#1+1&],{n,0,100}]]`.

## Conventions

* `stol` is copied verbatim from the merged statements `oeis-a200648` and `oeis-a200649` of this
  repository: it follows the program literally, over the reals, with `Real.goldenRatio`, `round`
  and the natural-number floor. `n / phi` is never a half-integer for `n ≥ 1` (`phi` is
  irrational), so the tie-breaking rule of `round` is irrelevant. The value `stol 0 = []` is a junk
  value (offset 1). The `decreasing_by` block only justifies the recursion.
* The binary indices of `k` are `k.bitIndices.map (· + 1)`: the 1-based positions of the 1s, in
  increasing order. `List.splitBy` with the relation `b = a + 1` is Mathematica's `Split` with the
  test `#2 == #1 + 1`: it groups maximal runs of consecutive integers.
* Row `m` of A385817 is the row of A245563 at the `m`-th (from 0) index `k` whose row has not
  occurred at any smaller index (`Nat.nth` of that predicate).
* The statement is for `n ≥ 2`, and in `ℤ`. At `n = 1` the entry sets `a(1) = 1` by convention (the
  representation `stol(1)` is empty) while row 0 of A385817 is empty, so the conjecture read
  literally gives -1 there; the data only match from `n = 2` on (the merged statement of A200648
  restricts to `n ≥ 2` for the same reason).

## Checks (done in Python, not in Lean: `stol` is defined over the reals)

With floating-point `phi`, the program above gives a(1..100) equal to the 100 listed terms of
A200650 that were compared, the run-length rows with duplicates removed reproduce rows 0..21 of
A385817 as listed in its example section, and a(n) = (length of row n-1) - 1 for 2 ≤ n ≤ 100.
-/

namespace OMA.S_oeis_a200650

/-- The Stolarsky representation of `n`, as in the PARI and Mathematica programs of A200650. -/
noncomputable def stol (n : ℕ) : List ℕ :=
  if h : n ≤ 1 then []
  else if (n : ℤ) ≠ round ((round ((n : ℝ) / Real.goldenRatio) : ℝ) * Real.goldenRatio) then
    stol (⌊(n : ℝ) / Real.goldenRatio ^ 2⌋₊ + 1) ++ [0]
  else
    stol (round ((n : ℝ) / Real.goldenRatio)).toNat ++ [1]
termination_by n
decreasing_by
  · have h2 : (2 : ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
    have hsq := Real.goldenRatio_sq
    have h1 := Real.one_lt_goldenRatio
    have hlt : (n : ℝ) / Real.goldenRatio ^ 2 < ((n - 1 : ℕ) : ℝ) := by
      rw [div_lt_iff₀ (by positivity), Nat.cast_sub (by omega), hsq]
      push_cast
      nlinarith
    have := (Nat.floor_lt' (by omega)).2 hlt
    omega
  · have h2 : (2 : ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
    have hsq := Real.goldenRatio_sq
    have h1 := Real.one_lt_goldenRatio
    have hlt : (n : ℝ) / Real.goldenRatio + 1 / 2 < ((n : ℤ) : ℝ) := by
      have : (n : ℝ) / Real.goldenRatio < n - 1 / 2 := by
        rw [div_lt_iff₀ (by positivity)]
        nlinarith
      push_cast
      linarith
    have := Int.floor_lt.2 hlt
    rw [← round_eq] at this
    omega

/-- A200650: the number of 0's in the Stolarsky representation of `n` (with `a(1) = 1`, the
convention of the entry). -/
noncomputable def a (n : ℕ) : ℕ := if n = 1 then 1 else (stol n).count 0

/-- Row `k` of A245563: the lengths of the maximal runs of the binary indices of `k`. -/
def runLengths (k : ℕ) : List ℕ :=
  ((k.bitIndices.map (· + 1)).splitBy (fun x y => y == x + 1)).map List.length

/-- Row `m` of A385817 (rows numbered from 0): the `m`-th distinct row of A245563, in order of
first appearance. -/
noncomputable def row (m : ℕ) : List ℕ :=
  runLengths (Nat.nth (fun k => ∀ j < k, runLengths j ≠ runLengths k) m)

/-- Conjecture in A200650 (Gus Wiseman, Jul 21 2025): `a(n)` is one less than the length of row
`n - 1` of A385817. -/
theorem main : ∀ n : ℕ, 2 ≤ n → (a n : ℤ) = ((row (n - 1)).length : ℤ) - 1 := by
  sorry

end OMA.S_oeis_a200650
