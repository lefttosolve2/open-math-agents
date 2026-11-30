import Mathlib

/-!
# A228942: highly composite numbers as unordered sums of two highly abundant numbers

Source: https://oeis.org/A228942
Credit: @synrize

A002182 lists the highly composite numbers: the positive `n` whose number of divisors exceeds that
of every smaller positive integer (`1, 2, 4, 6, 12, 24, 36, 48, 60, 120, ...`).
A002093 lists the highly abundant numbers: the positive `n` whose `sigma n` (the sum of the
positive divisors of `n`) exceeds `sigma m` for every smaller positive integer
(`1, 2, 3, 4, 6, 8, 10, 12, 16, 18, 20, 24, ...`).

A228942 is defined as: the number of decompositions of the `n`-th highly composite number into
unordered sums of two highly abundant numbers.  Its comment records the conjecture

  Conjecture: this sequence is always positive, analogous to sequence A045917 for the strong
  Goldbach conjecture.

i.e. every highly composite number (except the initial term `1`) is the sum of two highly
abundant numbers.

Reading of the source (conventions made explicit):
* `sigma n` is the sum of the positive divisors of `n` (A000203); it is used in the definition of
  A002093 and is written with `Nat.divisors`.
* `hcn n` is the `n`-th highly composite number with offset 1 (`hcn 1 = 1`, `hcn 2 = 2`,
  `hcn 3 = 4`, `hcn 4 = 6`, ...), matching the offset 1 and the data of A002182.
* An unordered sum `x + y = hcn n` means `x <= y`, so `x` ranges over `1, ..., hcn n / 2`; a
  middle term `x = y` (when `hcn n` is even) is counted once, as for A045917 in the Goldbach
  problem.
* The conjecture is stated for `n >= 2`.  The entry's data begins with `a(1) = 0` (`1` is not the
  sum of two positive highly abundant numbers), so the literal phrase "always positive" cannot
  include `n = 1`; for all `n >= 2` recorded in the entry the value is positive
  (`a(2) = 1`, `a(3) = 2`, `a(4) = 2`, ..., e.g. `24 = 4 + 20 = 6 + 18 = 8 + 16 = 12 + 12` gives
  `a(6) = 4`), and that is the assertion formalised here.
-/

namespace OMA.S_oeis_a228942

/-- A000203: the sum of the positive divisors of `n`. -/
def sigma (n : ℕ) : ℕ := n.divisors.sum (fun d => d)

/-- A002093: `n` is highly abundant when `n > 0` and `sigma n` exceeds `sigma m` for every
`m < n`. -/
def IsHighlyAbundant (n : ℕ) : Prop :=
  0 < n ∧ ∀ m : ℕ, m < n → sigma m < sigma n

/-- A002182: `n` is highly composite when `n > 0` and `n` has more divisors than every `m < n`. -/
def IsHighlyComposite (n : ℕ) : Prop :=
  0 < n ∧ ∀ m : ℕ, m < n → (Nat.divisors m).card < (Nat.divisors n).card

/-- The `n`-th highly composite number (A002182), offset 1: `hcn 1 = 1`, `hcn 2 = 2`,
`hcn 3 = 4`, `hcn 4 = 6`, `hcn 5 = 12`, ... -/
noncomputable def hcn (n : ℕ) : ℕ := Nat.nth IsHighlyComposite (n - 1)

/-- A228942: the number of unordered decompositions of the `n`-th highly composite number into a
sum of two highly abundant numbers. -/
noncomputable def a (n : ℕ) : ℕ := by
  classical
  exact ((Finset.range (hcn n / 2 + 1)).filter
    (fun x : ℕ => 0 < x ∧ IsHighlyAbundant x ∧ IsHighlyAbundant (hcn n - x))).card

/-- The conjecture recorded in A228942 (Jaycob Coleman, Sep 08 2013): every highly composite
number other than `1` is an unordered sum of two highly abundant numbers, i.e. the sequence
A228942 is positive from its second term on. -/
theorem main : ∀ n : ℕ, 2 ≤ n → 0 < a n := by
  sorry

end OMA.S_oeis_a228942
