import Mathlib

/-!
# eₙ₊₁ = eₙ/(eₙ + 2) with e₀ > −1 converges to 0

The question: the sequence `eₙ₊₁ = eₙ/(eₙ + 2)` with `e₀ > −1` converges to `0`. With `m = min(e₀, 0) > −1`, every term stays `≥ m`, so `eₙ + 2 ≥ m + 2 > 1` and `|eₙ₊₁| ≤ |eₙ|/(m + 2)`. The terms are bounded by a geometric sequence with ratio `1/(m + 2) < 1`.

Source: https://math.stackexchange.com/questions/2154227
-/

namespace OMA.S_mse_2154227

theorem main : ∀ e : ℕ → ℝ, -1 < e 0 → (∀ n, e (n + 1) = e n / (e n + 2)) → Filter.Tendsto e Filter.atTop (nhds 0) := by
  sorry

end OMA.S_mse_2154227
