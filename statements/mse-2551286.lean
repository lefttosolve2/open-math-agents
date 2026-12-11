import Mathlib

/-!
# No field with at least 3 elements has a/b + c/d = (a + c)/(b + d) whenever b, d, b + d ≠ 0

The question: prove that no field `K` with at least 3 elements satisfies `a/b + c/d = (a + c)/(b + d)` for all `a, c ∈ K` and all nonzero `b, d` with `b + d ≠ 0`. With three distinct elements, some `d` has `d ≠ 0` and `1 + d ≠ 0`; then `a = b = 1`, `c = 0` gives `1 = 1/(1 + d)`, so `d = 0`.

Source: https://math.stackexchange.com/questions/2551286
-/

namespace OMA.S_mse_2551286

theorem main : ∀ (K : Type) [Field K], (∃ x y z : K, x ≠ y ∧ x ≠ z ∧ y ≠ z) → ¬ ∀ a b c d : K, b ≠ 0 → d ≠ 0 → b + d ≠ 0 → a / b + c / d = (a + c) / (b + d) := by
  sorry

end OMA.S_mse_2551286
