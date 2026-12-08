import Mathlib

/-!
# (aⁿ − bⁿ)/(aⁿ + bⁿ) → 1, 0 or −1 according as a > b, a = b or a < b

The question: evaluate `lim_{n→∞} (aⁿ − bⁿ)/(aⁿ + bⁿ)` for `a, b > 0`. The limit is `1` if `a > b`, `0` if `a = b`, and `−1` if `a < b`. For `a > b`, dividing by `aⁿ` gives `(1 − (b/a)ⁿ)/(1 + (b/a)ⁿ)` with `(b/a)ⁿ → 0`; the case `a < b` is the negative of the swapped case.

Source: https://math.stackexchange.com/questions/2075464
-/

namespace OMA.S_mse_2075464

theorem main : ∀ a b : ℝ, 0 < a → 0 < b → (b < a → Filter.Tendsto (fun n : ℕ => (a ^ n - b ^ n) / (a ^ n + b ^ n)) Filter.atTop (nhds 1)) ∧ (a = b → Filter.Tendsto (fun n : ℕ => (a ^ n - b ^ n) / (a ^ n + b ^ n)) Filter.atTop (nhds 0)) ∧ (a < b → Filter.Tendsto (fun n : ℕ => (a ^ n - b ^ n) / (a ^ n + b ^ n)) Filter.atTop (nhds (-1))) := by
  sorry

end OMA.S_mse_2075464
