import Mathlib

/-!
# A bounded sequence with x_{n+1} ≥ x_n − 1/2ⁿ converges

The question: let `(xₙ)` be bounded with `x_{n+1} ≥ xₙ − 1/2ⁿ` for every `n ∈ ℕ`; show that `(xₙ)` converges. The condition is taken for `n ≥ 1`. Then `yₙ = xₙ − 2(1/2)ⁿ` is nondecreasing from `n = 1` and bounded above, so it converges, and `xₙ = yₙ + 2(1/2)ⁿ` converges too.

Source: https://math.stackexchange.com/questions/2660690
-/

namespace OMA.S_mse_2660690

theorem main : ∀ x : ℕ → ℝ, BddAbove (Set.range x) → BddBelow (Set.range x) → (∀ n, 1 ≤ n → x (n + 1) ≥ x n - 1 / 2 ^ n) → ∃ L, Filter.Tendsto x Filter.atTop (nhds L) := by
  sorry

end OMA.S_mse_2660690
