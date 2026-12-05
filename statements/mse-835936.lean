import Mathlib

/-!
# a₁ = 2/3, aₙ₊₁ = aₙ − aₙ² converges to 0

The question: let `a₁ = 2/3` and `a_{n+1} = aₙ − aₙ²`; show the sequence converges and find its limit. The limit is `0`. By induction `0 < aₙ < 1` and `n aₙ ≤ 1` (since `(n+1)(a − a²) − 1 = −(1 − na)(1 − a) − a²`), so `0 < aₙ ≤ 1/n`.

Source: https://math.stackexchange.com/questions/835936
-/

namespace OMA.S_mse_835936

theorem main : ∀ a : ℕ → ℝ, a 1 = 2 / 3 → (∀ n, 1 ≤ n → a (n + 1) = a n - a n ^ 2) → Filter.Tendsto a Filter.atTop (nhds 0) := by
  sorry

end OMA.S_mse_835936
