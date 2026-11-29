import Mathlib

/-!
# A006577: total stopping time in the '3x+1' problem

Source: https://oeis.org/A006577
Credit: @gaudinfrederic

Definition (OEIS): `a(n)` is the number of halving and tripling steps to
reach `1` in the `3x+1` problem, or `-1` if `1` is never reached.

Conjecture (verbatim in the entry, the Collatz conjecture): "start with
any number n. If n is even, divide it by 2, otherwise multiply it by 3
and add 1. Do we always reach 1? This is a famous unsolved problem. It
is conjectured that the answer is yes."

Two further observations in the entry are not formalized: the heuristic
that about half of the terms satisfy `a(i) = a(i+1)` (a density claim)
and the suggestion that `5` is the only `n` with `a(n) = n`.

## Encoding

* `f n` is the Collatz map `n / 2` for even `n`, `3 n + 1` for odd `n`.
* `main` states: every `n ≥ 1` reaches `1` after finitely many
  iterations of `f`. Guard `n ≥ 1` only: `f 0 = 0` is a fixed point.
-/

namespace OMA.S_oeis_a006577

/-- The Collatz map: `n / 2` if `n` is even, `3 n + 1` if `n` is odd. -/
def f (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else 3 * n + 1

/-- The Collatz conjecture: every `n ≥ 1` reaches `1` under `f`. -/
theorem main : ∀ n : ℕ, 1 ≤ n → ∃ t : ℕ, Nat.iterate f t n = 1 := by
  sorry

end OMA.S_oeis_a006577
