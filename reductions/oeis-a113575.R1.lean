import OMAStatements.S_oeis_a113575
import Mathlib

/-! # Reduction oeis-a113575.R1 - palindromic primes `≡ 1 mod n`, table vs tail

The conjecture: for every `n ≥ 1` there is a `(2n-1)`-digit palindromic prime
`p` with `n ∣ p - 1`, so `a n` (the `sInf` of those primes) is positive. Split
at `n = 100`:

* `H1` : `1 ≤ n ≤ 100`, discharged by a finite table of palindromic-prime
  witnesses (each `n` in this range has a computationally checkable witness,
  which puts `a n` inside a nonempty set of positive numbers).
* `H2` : `n > 100`, the open tail needing a uniform construction. -/

namespace OMA.R_oeis_a113575_R1

/-- Table range: indices `1 ≤ n ≤ 100` give a nonzero term. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ 100 → 0 < OMA.S_oeis_a113575.a n

/-- Tail: every index `n > 100` gives a nonzero term. -/
def H2 : Prop :=
  ∀ n : ℕ, 100 < n → 0 < OMA.S_oeis_a113575.a n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a113575.main := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge n 101 with hb | hb
  · exact h1 n hn (by omega)
  · exact h2 n (by omega)

end OMA.R_oeis_a113575_R1
