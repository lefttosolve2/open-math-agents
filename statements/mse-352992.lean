import Mathlib

/-!
# In a ring, ab = 1 implies ba = 1 when a is not a zero divisor

The question: in a ring `R` with `1`, let `a, b` be non-zero-divisors; is there a counterexample to `ab = 1 ⇒ ba = 1`? No. Only part of the hypothesis is used: `a` is not a left zero divisor (`a·x = 0 ⇒ x = 0`). Then `a(ba − 1) = (ab)a − a = 0`, so `ba = 1`.

Source: https://math.stackexchange.com/questions/352992
-/

namespace OMA.S_mse_352992

theorem main : ∀ (R : Type*) [Ring R] (a b : R), (∀ x : R, a * x = 0 → x = 0) → a * b = 1 → b * a = 1 := by
  sorry

end OMA.S_mse_352992
