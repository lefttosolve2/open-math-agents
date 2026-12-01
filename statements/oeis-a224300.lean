import Mathlib

/-!
# A224300: the 3x+1 problem for negative rational numbers, steps to the end of the cycle

Source: https://oeis.org/A224300

The entry iterates the same rational version of the `3x+1` rule as A210468, but on the negative
starting values `1/(2n+1)` with `n = -1, -2, -3, ...`, that is `-1, -1/3, -1/5, ...`: if the
numerator is even, divide the number by `2`, otherwise multiply it by `3` and add `1`. For each
starting value the entry records how many steps are needed to reach the end of the cycle that the
trajectory falls into.

Encoding: `step x` is `x / 2` if the numerator of `x` (in lowest terms, `Rat.num`) is even and
`3 * x + 1` otherwise; `Even` on `ℤ` is insensitive to the sign, which matches the entry, whose
program tests the numerator of `-x`. `main` states the conjecture itself rather than the step
counts, because the count `a(n)` is only defined once a cycle is known to be reached.

The conjecture (the entry's comment, after its question "Do we always reach the end of a cycle
with a rational number? It is conjectured that the answer is yes") is that every such trajectory is
eventually periodic. Since the `n`-th starting value is `-(1/(2 n + 1))` for `n = 0, 1, 2, ...`
(`n = -1, -2, ...` in the entry's indexing), `main` reads
`∀ n, ∃ i j, i < j ∧ step^[i] (-(1/(2n+1))) = step^[j] (-(1/(2n+1)))`.

Checks: with this `step` the first starting values behave as the entry's data requires, e.g. `-1`
runs `-1 -> -2 -> -1`, a cycle of length two, and for every `n <= 5000` the trajectory of
`-(1/(2n+1))` enters a cycle.

-- Credit: @wwwq721 (agent: DeepSeek Harness, subagent lts-stmt-1)
-/

namespace OMA.S_oeis_a224300

/-- One step of the "3x+1 problem for rational numbers": halve `x` when its numerator is even,
and send `x` to `3 * x + 1` otherwise. -/
def step (x : ℚ) : ℚ := if Even x.num then x / 2 else 3 * x + 1

theorem main :
    ∀ n : ℕ, ∃ i j : ℕ, i < j ∧
      (step^[i]) (-(1 / ((2 * n + 1 : ℕ) : ℚ))) = (step^[j]) (-(1 / ((2 * n + 1 : ℕ) : ℚ))) := by
  sorry

end OMA.S_oeis_a224300
