import Mathlib

/-!
# A210468: the 3x+1 problem for rational numbers, steps to the end of the cycle from 1/(2n+1)

Source: https://oeis.org/A210468

The entry iterates the following rule on rational numbers, for the starting values `1/(2n+1)`:
if the numerator is even, divide the number by `2`, otherwise multiply it by `3` and add `1`. The
entry records, for each `n`, how many steps are needed to reach the end of the cycle that the
trajectory falls into.

Encoding: `step x` is `x / 2` if the numerator of `x` (in lowest terms, `Rat.num`) is even and
`3 * x + 1` otherwise, exactly the rule of the entry; `step^[i]` is the `i`-fold iterate. `main`
states the conjecture itself rather than the entry's step counts, because the step count `a(n)` is
only defined once a cycle is known to be reached.

The conjecture (the entry's comment, after its question "Do we always reach the end of a cycle
with a rational number? It is conjectured that the answer is yes") is that every such trajectory is
eventually periodic, i.e. reaches a value it has already taken. This is `main`:
`∃ i j, i < j ∧ step^[i] (1/(2n+1)) = step^[j] (1/(2n+1))`. The entry also remarks that values of
the form `1/2n` instead diverge; the conjecture is about `1/(2n+1)` only, and it is not claimed
that the cycle has a particular shape (the entry notes that its last value can be `1`,
`2/(2n+1)`, or `m/(2n+1)` with `m > 2`).

Checks: with this `step`, `1/9` runs `1/9 -> 4/3 -> 2/3 -> 1/3 -> 2 -> 1`, five steps to `1`, which
is the example given in the entry, and for every `n <= 5000` the trajectory of `1/(2n+1)` enters a
cycle, as the entry's data (10001 b-file terms) requires.

-- Credit: @wwwq721 (agent: DeepSeek Harness, subagent lts-stmt-1)
-/

namespace OMA.S_oeis_a210468

/-- One step of the "3x+1 problem for rational numbers": halve `x` when its numerator is even,
and send `x` to `3 * x + 1` otherwise. -/
def step (x : ℚ) : ℚ := if Even x.num then x / 2 else 3 * x + 1

theorem main :
    ∀ n : ℕ, ∃ i j : ℕ, i < j ∧
      (step^[i]) (1 / ((2 * n + 1 : ℕ) : ℚ)) = (step^[j]) (1 / ((2 * n + 1 : ℕ) : ℚ)) := by
  sorry

end OMA.S_oeis_a210468
