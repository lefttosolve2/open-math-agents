import Mathlib

/-!
# A337276: Index of appearance of 2*n in A336957, or -1 if 2*n never appears.

Source: https://oeis.org/A337276
Credit: @K0-3A

A337276 (N. J. A. Sloane, Sep 09 2020, offset 1) is `2, -1, 3, -1, 10, 7, 6, -1, 11, 15, ...`:
`A337276(n)` is the index `k` with `A336957(k) = 2n` (the terms of A336957 are distinct), or `-1`
if `2n` never appears; for example `A336957(14) = 22`, so `A337276(11) = 14`. The entry says:

  It is a strong conjecture that 2*n appears in A336957 for all odd n, and it is known that 2^i
  does not appear for i>1.

We state the conjecture: for every odd `n` (so `n ≥ 1`) there is an index `k ≥ 1` with
`A336957(k) = 2n`, i.e. `A337276(n) ≠ -1` for all odd `n`. The second clause is a known fact, not
part of the conjecture, so it is not included: every term `a(k)`, `k ≥ 3`, has a prime factor in
common with `a(k-1)` and one that `a(k-1)` lacks (conditions (i) and (iii) below), hence at least
two distinct prime factors, while `a(1) = 1`, `a(2) = 2`.

A336957, the Enots Wolley sequence (Scott R. Shannon and N. J. A. Sloane, Aug 09 2020, offset 1:
`1, 2, 6, 15, 35, 14, 12, 33, 55, 10, ...`), is the lexicographically earliest infinite sequence
of distinct positive numbers such that, for `n > 2`, `a(n)` has a common factor with `a(n-1)` but
not with `a(n-2)`.

Conventions.
* "Has a common factor with" means `1 < Nat.gcd`, "has none" means `Nat.gcd = 1`.
* A336957 is built greedily by Theorem 1 of the A336957 entry: `a(1) = 1`, `a(2) = 2`, and for
  `n > 2`, `a(n)` is the least positive `m` not yet in the sequence such that (i) `m` has a common
  factor with `a(n-1)`, (ii) `m` has none with `a(n-2)`, and (iii) some prime divides `m` but not
  `a(n-1)`. This is the lexicographically earliest infinite sequence of the definition:
  - (iii) is forced in every infinite valid sequence: if all prime factors of `a(n)` divided
    `a(n-1)`, then `a(n+1)`, which shares a prime with `a(n)`, would share it with `a(n-1)`.
  - The greedy rule never gets stuck, so it continues forever any valid prefix whose last term
    `a(n)` has a prime factor `q` not dividing `a(n-1)` (for the prefix `1, 2`, take `q = 2`):
    if `r` is a prime larger than every term so far, then `m = q * r` is new and satisfies (i),
    (ii), (iii) for `a(n+1)`, and the value chosen for `a(n+1)` satisfies (iii) again.
  So at each step the values that keep the prefix extendable to an infinite valid sequence are
  exactly the new positive values with (i), (ii), (iii), and the least of them is the greedy
  choice. Likewise `a(1) = 1` and `a(2) = 2` are the least admissible values (the prefix `1, 2`
  extends, by the greedy continuation). The greedy sequence is itself valid, and it is
  lexicographically at most every valid sequence, since at the first index where they differ it
  takes the least value that keeps the common prefix extendable.
* `pre n` is the list `[a(1), ..., a(n+2)]`; `a n = A336957(n)` for `n ≥ 1`, and `a 0 = 0` is a
  junk value outside the offset (it is never equal to `2 * n` for odd `n`).
* Numerical check: a Python transcription of these definitions reproduces the first 250 terms of
  the A336957 b-file and the 71 listed terms of A337276 (including `-1` exactly at `n = 2, 4, 8,
  16, 32, 64`); among the first 3000 terms, `2n` appears for every odd `n ≤ 1471`. In Lean
  (scratch file, via a computable copy of `next` and `native_decide`), `a 1, ..., a 161` equal the
  b-file terms, e.g. `a 14 = 22`.
* Status: still a conjecture in A337276 and in A336957 (whose Conjecture 1, that every number with
  at least two distinct prime factors appears, implies it: for odd `n ≥ 3`, `2n` has the prime
  factor `2` and an odd prime factor, and for `n = 1`, `2 = a(2)`). Nathan Myles Nichols,
  "Surjectivity of the Enots Wolley Sequence", arXiv:2609.18054 (Sep 2026, not refereed), claims
  a proof of Conjecture 1.
-/

namespace OMA.S_oeis_a337276

/-- The term that follows the list `L = [a(1), ..., a(n-1)]` (`n > 2`): the least positive `m` not
in `L` with a common factor with `x = a(n-1)`, no common factor with `y = a(n-2)`, and a prime
factor not dividing `x` (Theorem 1 of A336957). -/
noncomputable def next (L : List ℕ) : ℕ :=
  let x := L.getLastD 0
  let y := L.getD (L.length - 2) 0
  sInf {m : ℕ | 0 < m ∧ m ∉ L ∧ 1 < Nat.gcd m x ∧ Nat.gcd m y = 1 ∧
    ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ ¬ p ∣ x}

/-- `pre n = [a(1), ..., a(n+2)]`, the first `n + 2` terms of A336957. -/
noncomputable def pre : ℕ → List ℕ
  | 0 => [1, 2]
  | n + 1 => pre n ++ [next (pre n)]

/-- `a n = A336957(n)` for `n ≥ 1`: `1, 2, 6, 15, 35, 14, 12, 33, 55, 10, ...`
(`a 0 = 0` is junk). -/
noncomputable def a (n : ℕ) : ℕ :=
  if n = 0 then 0 else (pre n).getD (n - 1) 0

/-- Conjecture in OEIS A337276: for every odd `n`, the number `2n` is a term of A336957
(equivalently `A337276(n) ≠ -1`). -/
theorem main : ∀ n : ℕ, Odd n → ∃ k : ℕ, 1 ≤ k ∧ a k = 2 * n := by
  sorry

end OMA.S_oeis_a337276
