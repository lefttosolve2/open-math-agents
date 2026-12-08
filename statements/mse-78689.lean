import Mathlib

/-!
# The product Π (1 − 1/2ᵏ) has a positive limit

The question: is there an elementary proof that `Π_{k≥1} (1 − 1/2ᵏ)` is not `0`? The partial products decrease and stay `≥ 1/4`: by induction `Π_{k=1}^{n+1} (1 − 1/2ᵏ) ≥ 1/4 + 1/2ⁿ⁺²`. So they converge to a limit `L ≥ 1/4 > 0`. Here the factor index is `k + 1` for `k` in `range n`.

Source: https://math.stackexchange.com/questions/78689
-/

namespace OMA.S_mse_78689

theorem main : ∃ L : ℝ, 0 < L ∧ Filter.Tendsto (fun n : ℕ => ∏ k ∈ Finset.range n, (1 - 1 / (2 : ℝ) ^ (k + 1))) Filter.atTop (nhds L) := by
  sorry

end OMA.S_mse_78689
