import Mathlib

/-!
# A285902: Total number of partitions of all positive integers <= n into an even number of consecutive parts.

Source: https://oeis.org/A285902
Credit: @bufoproover

For every index `n ≥ 1`, conjecturally `a(n)` is also the total number of
pairs of equidistant subparts in the symmetric representations of `sigma(m)`
for `1 ≤ m ≤ n`, where `sigma(m)` is the sum of the positive divisors of `m`.
The defining count for `a(n)` counts each partition once by its positive
first part `s` and its positive even length `k`: its parts are
`s, s + 1, ..., s + k - 1` and sum to `m`. ([oeis.org](https://oeis.org/A285902/internal))

For each `m`, let `L` be the largest length with `1 + ... + L ≤ m`.
In the left half of the width profile, the width at column `j` is the
alternating prefix sum through length `j` of the consecutive-part partition
counts, with a plus sign at length 1. The full profile has columns
`1, ..., 2 * L` and appends the left half in reverse order. Widths outside
these columns are taken to be zero. ([oeis.org](https://oeis.org/A003056))

The unit-width layers are indexed from 1 through the maximum width.
A subpart in layer `h` is a maximal nonempty interval `[l, r]` of columns
whose widths are at least `h`. An equidistant pair consists of two distinct
subparts in the same layer exchanged by reflection, which sends `[l, r]`
to `[2 * L + 1 - r, 2 * L + 1 - l]`. Count the pair once, using the member
with the smaller left endpoint; a subpart fixed by reflection is not
counted. ([oeis.org](https://oeis.org/A279387))
-/

namespace OMA.S_oeis_a285902

open scoped BigOperators

def partitionStarts (m k : ℕ) : Finset ℕ :=
  (Finset.Icc 1 m).filter fun s =>
    (∑ i ∈ Finset.range k, (s + i)) = m

noncomputable def a285902 (n : ℕ) : ℕ := by
  classical
  exact ∑ m ∈ Finset.Icc 1 n,
    ∑ k ∈ (Finset.Icc 1 m).filter (fun k => Even k),
      (partitionStarts m k).card

def halfLength (m : ℕ) : ℕ :=
  (Nat.sqrt (8 * m + 1) - 1) / 2

def width (m j : ℕ) : ℕ :=
  let last := 2 * halfLength m
  if 1 ≤ j ∧ j ≤ last then
    Int.toNat (∑ k ∈ Finset.Icc 1 (min j (last + 1 - j)),
      (-1 : ℤ) ^ (k - 1) * ((partitionStarts m k).card : ℤ))
  else 0

noncomputable def subparts (m h : ℕ) : Finset (ℕ × ℕ) := by
  classical
  let columns := Finset.Icc 1 (2 * halfLength m)
  exact (columns.product columns).filter fun p =>
    p.1 ≤ p.2 ∧
      (∀ j ∈ Finset.Icc p.1 p.2, h ≤ width m j) ∧
      width m (p.1 - 1) < h ∧ width m (p.2 + 1) < h

def reflectSubpart (m : ℕ) (p : ℕ × ℕ) : ℕ × ℕ :=
  let t := 2 * halfLength m + 1
  (t - p.2, t - p.1)

noncomputable def mirrorPairCount (m : ℕ) : ℕ := by
  classical
  let maxWidth := (Finset.Icc 1 (2 * halfLength m)).sup (width m)
  exact ∑ h ∈ Finset.Icc 1 maxWidth,
    let parts := subparts m h
    (parts.filter fun p =>
      p.1 < (reflectSubpart m p).1 ∧ reflectSubpart m p ∈ parts).card

theorem main : ∀ n : ℕ, 1 ≤ n →
    a285902 n = (∑ m ∈ Finset.Icc 1 n, mirrorPairCount m) := by
  sorry

end OMA.S_oeis_a285902
