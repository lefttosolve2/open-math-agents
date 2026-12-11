import Mathlib

/-!
# The rational numbers cannot be listed in increasing order

The question (Ash, Real Variables, 1.2 #6): show that it is impossible to list the rational numbers in increasing order. A listing in increasing order is a strictly increasing sequence `f : ℕ → ℚ` that hits every rational. The rational `f 0 − 1` would have to be some `f n ≥ f 0`, a contradiction.

Source: https://math.stackexchange.com/questions/2136882
-/

namespace OMA.S_mse_2136882

theorem main : ¬ ∃ f : ℕ → ℚ, StrictMono f ∧ Function.Surjective f := by
  sorry

end OMA.S_mse_2136882
