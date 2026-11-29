import Mathlib

/-!
# A216227: primes that do not appear in the Euclid-Mullin sequence A000946

Source: https://oeis.org/A216227
Credit: @trnorga

A000946 is Mullin's second sequence: `a(1) = 2` and `a(n+1)` is the LARGEST prime factor of
`1 + a(1) * ... * a(n)`, so `a = 2, 3, 7, 43, 139, 50207, 340999, 2365347734339, ...`.
A216227 lists the primes that never occur in it: `5, 11, 13, 17, 19, 23, 29, 31, 37, 41, 47,
53, 59, 61, 67, 71, 73, ...` (Cox and van der Poorten showed that `5, 11, 13, 17, ...` are
missing; Booker showed that infinitely many primes are missing).

The entry states the conjecture formalized here: the sequence is known to continue
indefinitely, but it is not known whether the set of primes it omits is recursively
enumerable; Cox and van der Poorten conjectured that it is. `REPred` is Mathlib's notion of a
recursively enumerable predicate (a predicate whose set of witnesses is the domain of a
computable partial function), so `main` says exactly that the omitted primes form an r.e. set.

The entry is read with A000946's offset 1 as index 0 below: `em 0 = 2` is A000946's `a(1)`.

Controls (computed out of band):
* `em 0` to `em 8` reproduce `2, 3, 7, 43, 139, 50207, 340999, 2365347734339,
  4680225641471129`, the first nine terms of A000946.
* The primes below 74 that occur among `em 0` to `em 8` are exactly `2, 3, 7, 43`, so the
  primes below 74 omitted by the sequence are exactly `5, 11, 13, 17, 19, 23, 29, 31, 37, 41,
  47, 53, 59, 61, 67, 71, 73`: the seventeen listed terms of A216227.
-/

namespace OMA.S_oeis_a216227

/-- The largest prime factor of `m`, and `0` when `m` has none. -/
def maxPrimeFactor (m : ℕ) : ℕ :=
  Nat.findGreatest (fun p => p.Prime ∧ p ∣ m) m

/-- One step of the recursion: from the running product and the last term to the next pair. -/
def emStep (s : ℕ × ℕ) : ℕ × ℕ :=
  let t := maxPrimeFactor (s.1 + 1)
  (s.1 * t, t)

/-- A000946 (Mullin's second sequence), indexed from `0`: the running product and last term. -/
def emAux : ℕ → ℕ × ℕ
  | 0 => (2, 2)
  | n + 1 => emStep (emAux n)

/-- A000946 (Mullin's second sequence): `em 0 = 2` and `em (n+1)` is the largest prime factor
of `1 + em 0 * ... * em n`. -/
def em (n : ℕ) : ℕ := (emAux n).2

/-- Conjecture of Cox and van der Poorten, as recorded in A216227: the primes that do not occur
in A000946 form a recursively enumerable set. -/
theorem main : REPred (fun p : ℕ => p.Prime ∧ ∀ n : ℕ, em n ≠ p) := by
  sorry

end OMA.S_oeis_a216227
