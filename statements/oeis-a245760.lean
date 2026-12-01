import Mathlib

/-!
# A245760: maximal multiplicative persistence

Source: https://oeis.org/A245760
Credit: @Maticfu

The multiplicative persistence of `n` in base `b` is the number of times the digit product must be
iterated, starting from `n`, to reach a number `< b` (a single digit); `A245760 n` is the maximum of
these over all bases `b ≥ 2`,

  `0, 1, 1, 1, 1, 1, 1, 2, 1, 2, 2, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, ...`.

The entry records the question whether this sequence is bounded, i.e. whether multiplicative
persistence is bounded by a constant independently of `n` and `b`; a later comment there
(B. Gimby, Jul 12 2025) states that Theorem 1 of the Lamont-Smith paper implies that it is not.
`main` states unboundedness in the form that uses no max: for every bound `N` there are `n` and a
base `b ≥ 2` with persistence at least `N`.

The rendering was checked against the data: the maximum of the persistence defined here over
`b ≤ n + 1` reproduces the entry's first 60 terms exactly, and its maximum over `n < 3000` is `12`.
-/

namespace OMA.S_oeis_a245760

/-- The product of the base-`b` digits of `n`. -/
def dprod (b n : ℕ) : ℕ := (Nat.digits b n).prod

/-- Multiplicative persistence of `n` in base `b`: the number of iterations of the digit product
needed to reach a single digit. Each application of `dprod b` sends `n ≥ b` to a smaller number, so
`n` iterations suffice and the fuel `n` loses nothing. -/
def pers : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | k + 1, b, n => if n < b then 0 else 1 + pers k b (dprod b n)

/-- A245760: multiplicative persistence is unbounded over all integers and bases, i.e. the sequence
of maximal persistence in a base is unbounded. -/
theorem main : ∀ N : ℕ, ∃ n b : ℕ, 2 ≤ b ∧ N ≤ pers n b n := by
  sorry

end OMA.S_oeis_a245760
