import Mathlib

/-!
# f(m, n) = (3m + n, n²) on ℕ × ℕ is one-to-one but not onto

The question: is `f : ℕ × ℕ → ℕ × ℕ`, `f(m, n) = (3m + n, n²)`, one-to-one, and is it onto? It is one-to-one: equal second parts give equal `n`, then equal first parts give equal `m`. It is not onto: `(0, 1)` would need `3m + n = 0`, so `n = 0`, but `0² ≠ 1`.

Source: https://math.stackexchange.com/questions/591994
-/

namespace OMA.S_mse_591994

theorem main : Function.Injective (fun p : ℕ × ℕ => (3 * p.1 + p.2, p.2 ^ 2)) ∧ ¬ Function.Surjective (fun p : ℕ × ℕ => (3 * p.1 + p.2, p.2 ^ 2)) := by
  sorry

end OMA.S_mse_591994
