import Mathlib

/-!
# Arguments for the second Hardy–Littlewood conjecture being false?

Source: https://mathoverflow.net/questions/173670
Credit: @lightsmite

The question (user45947, MathOverflow, 2014) states: "Assume that `x, y > 2`, and that `x < y`.
Then the second Hardy–Littlewood conjecture states that `π(x + y) - π(y) ≤ π(x)`." The question
asks for heuristics why it is believed false; the precise claim formalized here is the conjecture
itself, exactly as the source states it.

Formalization notes:
* `x` and `y` are natural numbers. The real-variable reading is trivially false
  (`x = 2.5`, `y = 2.6`: `π(5.1) - π(2.6) = 3 - 1 = 2 > 1 = π(2.5)`), and the conjecture of
  Hardy and Littlewood is about integers, so the integer reading is the standard one.
* `π` is `Nat.primeCounting` (`π(n)` = number of primes `≤ n`).
* The subtraction is moved to the other side (`π(x + y) ≤ π(x) + π(y)`), which avoids truncated
  ℕ subtraction and is equivalent since `π(y) ≤ π(x + y)`.
* Ranges as in the source: `2 < x`, `2 < y`, `x < y`. Checked numerically: no violation for
  `3 ≤ x < y < 400`.
-/

namespace OMA.S_mo_173670

theorem main :
    ∀ x y : ℕ, 2 < x → 2 < y → x < y →
      Nat.primeCounting (x + y) ≤ Nat.primeCounting x + Nat.primeCounting y := by
  sorry

end OMA.S_mo_173670
