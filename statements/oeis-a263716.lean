import Mathlib

/-!
# A263716: Collatz trajectories in order of first appearance

Source: https://oeis.org/A263716
Credit: @gaudinfrederic

Definition (OEIS): the irregular triangle read by rows giving the
trajectories of `n` in the Collatz problem, flattened and with all the
repeated terms deleted - the numbers of the Collatz conjecture in the
order of their first appearance.

Conjecture (verbatim in the entry): "On the Collatz conjecture this
sequence is a permutation of the positive integers." `main` states
the Collatz conjecture on which that permutation property rests:
every `n ≥ 1` eventually reaches `1` under the Collatz map, hence
appears in the triangle.

## Encoding

* `f n = n / 2` for even `n`, `3 n + 1` for odd `n`.
* `main`: every `n ≥ 1` reaches `1` after finitely many iterations.
  `n ≥ 1` only: `f 0 = 0` is a fixed point.
-/

namespace OMA.S_oeis_a263716

/-- The Collatz map: `n / 2` if `n` is even, `3 n + 1` if `n` is
odd. -/
def f (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else 3 * n + 1

/-- The Collatz conjecture cited in A263716: every `n ≥ 1` reaches
`1` under `f`, so every positive integer appears in the triangle and
the sequence is a permutation of the positive integers. -/
theorem main : ∀ n : ℕ, 1 ≤ n → ∃ t : ℕ, Nat.iterate f t n = 1 := by
  sorry

end OMA.S_oeis_a263716
