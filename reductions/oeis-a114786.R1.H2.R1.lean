import OMAReductions.R_oeis_a114786_R1
import Mathlib

/-! # Reduction oeis-a114786.R1.H2.R1: the A114786 tail splits by prefix length

`H2` says: for every `n > 100` there is `k ≥ 1` with `prefixed k (prime n)` prime.

`prefixed k p = 4 * R_k * 10^L + p` depends on the prime `p` only through `p` and its
decimal length `L = (Nat.digits 10 p).length`, so the tail splits into the ranges of `n`
where `prime n` has 3, 4, 5 or at least 6 decimal digits:

* `H1`: `n > 100` and `prime n < 1000` (3-digit primes).
* `H2`: `n > 100`, `1000 ≤ prime n < 10^4`.
* `H3`: `n > 100`, `10^4 ≤ prime n < 10^5`.
* `H4`: `n > 100`, `10^5 ≤ prime n` (6 or more digits).

`main` assembles them by case analysis on the size of `prime n`.

Note: this reduction is a pure bookkeeping split.  Each remaining hypothesis is the same
open problem restricted to a fixed decimal length of `prime n`, i.e. to a fixed family
`a_k = 4 R_k 10^L + p`; there is no known uniform construction of a prime in such a
family (Dirichlet does not apply: the sequence is not an arithmetic progression), and
for individual `p` the family can have no prime at all: OEIS A114786 notes
`a(346) = 0 or a(346) > 5000` for `p = prime 346 = 2339`, and a direct search here finds
no prime for that `p` with `k < 3000`.  It is a fair split of the computing work, not
progress on the difficulty. -/

namespace OMA.R_oeis_a114786_R1_H2_R1

open OMA.S_oeis_a114786

/-- 3-digit primes: `n > 100` and `prime n < 1000`. -/
def H1 : Prop :=
  ∀ n : ℕ, 100 < n → prime n < 1000 → HasPrime n

/-- 4-digit primes. -/
def H2 : Prop :=
  ∀ n : ℕ, 100 < n → 1000 ≤ prime n → prime n < 10 ^ 4 → HasPrime n

/-- 5-digit primes. -/
def H3 : Prop :=
  ∀ n : ℕ, 100 < n → 10 ^ 4 ≤ prime n → prime n < 10 ^ 5 → HasPrime n

/-- 6 or more digits. -/
def H4 : Prop :=
  ∀ n : ℕ, 100 < n → 10 ^ 5 ≤ prime n → HasPrime n

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a114786_R1.H2 := by
  intro h1 h2 h3 h4 n hn
  rcases lt_or_ge (prime n) 1000 with h | h
  · exact h1 n hn h
  · rcases lt_or_ge (prime n) (10 ^ 4) with h' | h'
    · exact h2 n hn h h'
    · rcases lt_or_ge (prime n) (10 ^ 5) with h'' | h''
      · exact h3 n hn h' h''
      · exact h4 n hn h''

end OMA.R_oeis_a114786_R1_H2_R1
