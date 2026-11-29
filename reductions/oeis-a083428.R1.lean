import OMAStatements.S_oeis_a083428
import Mathlib

/-! # Reduction oeis-a083428.R1 - prime from the digits of `1 .. 3n+1`, table vs tail

The conjecture: for every `n ≥ 1` some prime `p` uses exactly the multiset of
decimal digits of `1, 2, …, 3n+1` (the OEIS entry reports that the digit
multisets of `1 .. 3n` and `1 .. 3n-1` only give multiples of `3`, and records
no zero term). Split at `n = 100`:

* `H1` : `1 ≤ n ≤ 100`, discharged by a finite table of prime witnesses (each
  `n` in this range has a computationally checkable `p`; primality and the
  digit-multiset equality of a table entry are certifiable).
* `H2` : `n > 100`, the open tail needing a uniform construction. -/

namespace OMA.R_oeis_a083428_R1

/-- Table range: indices `1 ≤ n ≤ 100` are witnessed by a prime. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 100 → ∃ p : ℕ, p.Prime ∧
    Multiset.ofList (Nat.digits 10 p) = OMA.S_oeis_a083428.digitsMultisetUpTo (3 * n + 1)

/-- Tail: every index `n > 100` is witnessed by a prime. -/
def H2 : Prop :=
  ∀ n : ℕ, 100 < n → ∃ p : ℕ, p.Prime ∧
    Multiset.ofList (Nat.digits 10 p) = OMA.S_oeis_a083428.digitsMultisetUpTo (3 * n + 1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a083428.main := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge n 101 with hb | hb
  · exact h1 n hn (by omega)
  · exact h2 n (by omega)

end OMA.R_oeis_a083428_R1
