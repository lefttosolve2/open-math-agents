import Mathlib

/-!
# A210468: Collatz (3x+1) problem with rational numbers: number of steps to reach the end of the cycle starting with 1/(2n+1).

Source: https://oeis.org/A210468
Credit: @ssepic

The conjecture (comment section): "This variation of the "3x+1" problem with a class of
rational numbers is as follows: start with any number 1/(2n+1). If the numerator is even,
divide it by 2, otherwise multiply it by 3 and add 1. Do we always reach the end of a cycle
with a rational number? It is conjectured that the answer is yes." The sequence has offset 0,
so `n` ranges over `0, 1, 2, ...`.

The map acts on rationals in lowest terms: `x ↦ x / 2` if the numerator `x.num` is even and
`x ↦ 3 * x + 1` otherwise (the entry's example `1/9 -> 4/3 -> 2/3 -> 1/3 -> 2 -> 1` uses reduced
fractions). "Reaching the end of a cycle" means that the trajectory of `1/(2n+1)` eventually
enters a cycle, i.e. some value is repeated: `f^[i] x = f^[j] x` for some `i < j`.
-/

namespace OMA.S_oeis_a210468

/-- The rational 3x+1 map: halve if the (reduced) numerator is even, else `3x + 1`. -/
def f (x : ℚ) : ℚ := if Even x.num then x / 2 else 3 * x + 1

/-- For every `n ≥ 0`, the trajectory of `1/(2n+1)` under `f` reaches a cycle. -/
theorem main : ∀ n : ℕ, ∃ i j : ℕ, i < j ∧
    f^[i] (1 / (2 * n + 1)) = f^[j] (1 / (2 * n + 1)) := by
  sorry

end OMA.S_oeis_a210468
