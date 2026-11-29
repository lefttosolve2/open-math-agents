import Mathlib

/-!
# A251417: Lengths of runs of identical terms in A251416.

Source: https://oeis.org/A251417
Credit: @lightsmite

A098550 is the Yellowstone permutation: `A098550(n) = n` for `n ≤ 3`, and for `n > 3`,
`A098550(n)` is the smallest number not already used that shares a factor with `A098550(n-2)`
but has no common factor with `A098550(n-1)`. A251416(n) is the smallest positive integer not
in `{A098550(1), ..., A098550(n)}`, and A251417(n) is the length of the `n`-th run of identical
terms of A251416 (offset 1; data `1, 1, 1, 5, 1, 5, 1, 6, 1, 7, 1, 12, 8, 10, ...`).

The entry states two conjectures:
1. (Alexander R. Povolotsky, Dec 07 2014) `a(n) > 1` for `n > 18`.
2. (Reinhard Zumkeller, Dec 07 2014) `a(n) = A247253(n-5)` for `n > 12`, where A247253 is the
   sequence of first differences of A251239, the indices of the prime terms of A098550
   (`A247253(n) = A251239(n+1) - A251239(n)`, offset 1).

Conventions:
* The Yellowstone definitions follow `statements/oeis-a251416.lean`: `terms k` is the list of
  the first `k + 3` terms of A098550, newest first.
* `IsRunStart i` says that position `i ≥ 1` of A251416 starts a run (`i = 1`, or the term
  differs from the previous one). `runStart n` is the position where the `n`-th run starts
  (offset 1), and `a n = runStart (n + 1) - runStart n`. A251416 is unbounded (A098550 is a
  permutation), so there are infinitely many runs and `Nat.nth` enumerates all of them.
* `primeIndex n` is the `n`-th index `i ≥ 1` with `A098550(i)` prime (A251239, offset 1), and
  A247253 is computed in `ℤ`.
* The definitions reproduce the listed data (checked numerically for the first 3100 runs, which
  also agree with both conjectures).
-/

namespace OMA.S_oeis_a251417

/-- The next Yellowstone term after the list `L` (newest first): the least positive `m` not in `L`
with `gcd(m, L[0]) = 1` and `gcd(m, L[1]) > 1`. -/
noncomputable def next (L : List ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ m ∉ L ∧ Nat.gcd m (L.getD 0 0) = 1 ∧ 1 < Nat.gcd m (L.getD 1 0)}

/-- The first `k + 3` terms of A098550, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [3, 2, 1]
  | k + 1 => next (terms k) :: terms k

/-- A098550(n), the Yellowstone permutation (offset 1). -/
noncomputable def yellowstone (n : ℕ) : ℕ := (terms n).reverse.getD (n - 1) 0

/-- A251416(n): the smallest positive integer not among `A098550(1), ..., A098550(n)`. -/
noncomputable def missing (n : ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ ∀ i ∈ Finset.Icc 1 n, yellowstone i ≠ m}

/-- Position `i` (offset 1) of A251416 starts a run of identical terms. -/
def IsRunStart (i : ℕ) : Prop := i = 1 ∨ (2 ≤ i ∧ missing i ≠ missing (i - 1))

/-- The position where the `n`-th run of A251416 starts (offset 1). -/
noncomputable def runStart (n : ℕ) : ℕ := Nat.nth IsRunStart (n - 1)

/-- A251417(n): the length of the `n`-th run of identical terms of A251416. -/
noncomputable def a (n : ℕ) : ℕ := runStart (n + 1) - runStart n

/-- A251239(n): the `n`-th index `i ≥ 1` such that `A098550(i)` is prime (offset 1). -/
noncomputable def primeIndex (n : ℕ) : ℕ :=
  Nat.nth (fun i => 1 ≤ i ∧ (yellowstone i).Prime) (n - 1)

/-- A247253(n) = A251239(n+1) - A251239(n) (offset 1). -/
noncomputable def A247253 (n : ℕ) : ℤ := (primeIndex (n + 1) : ℤ) - primeIndex n

theorem main :
    (∀ n : ℕ, 18 < n → 1 < a n) ∧
    (∀ n : ℕ, 12 < n → (a n : ℤ) = A247253 (n - 5)) := by
  sorry

end OMA.S_oeis_a251417
