import Mathlib

/-!
# A076427: number of solutions of Pillai's equation a^x - b^y = n

Source: https://oeis.org/A076427
Credit: @gaudinfrederic

Definition (OEIS): `a(n)` is the number of solutions to Pillai's
equation `a^x - b^y = n`, with `a > 0`, `b > 0`, `x > 1`, `y > 1`.

Conjecture (verbatim in the entry): "This is the classic Diophantine
equation of S. S. Pillai, who conjectured that there are only a finite
number of solutions for each n. A generalization of Catalan's
conjecture that a^x - b^y = 1 has only one solution." `main` states
Pillai's conjecture: for each `n ≥ 1` the solution set is finite.

## Encoding

* Solutions are quadruples `(a, b, x, y) ∈ ℕ⁴` with `a, b > 0`,
  `x, y > 1` and `a ^ x - b ^ y = n` (natural subtraction; the
  equation forces `a ^ x > b ^ y` since `n ≥ 1`, so truncation adds
  no spurious solutions).
-/

namespace OMA.S_oeis_a076427

/-- Pillai's conjecture in A076427: for every `n ≥ 1`, the equation
`a ^ x - b ^ y = n` has only finitely many solutions with
`a, b > 0` and `x, y > 1`. -/
theorem main :
    ∀ n : ℕ, 1 ≤ n →
      {(a, b, x, y) : ℕ × ℕ × ℕ × ℕ |
        0 < a ∧ 0 < b ∧ 1 < x ∧ 1 < y ∧ a ^ x - b ^ y = n}.Finite := by
  sorry

end OMA.S_oeis_a076427
