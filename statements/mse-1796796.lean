import Mathlib

/-!
# If g(x) → M as x → a, then |g(x)| < 1 + |M| on a punctured neighbourhood of a

The question: if `lim_{x→a} g(x) = M`, show there is `δ > 0` with `0 < |x − a| < δ ⇒ |g(x)| < 1 + |M|`. Stated for `g : ℝ → ℝ` with the limit taken over `x ≠ a`. Take `ε = 1`: then `|g(x)| ≤ |g(x) − M| + |M| < 1 + |M|`.

Source: https://math.stackexchange.com/questions/1796796
-/

namespace OMA.S_mse_1796796

theorem main : ∀ (g : ℝ → ℝ) (a M : ℝ), Filter.Tendsto g (nhdsWithin a {a}ᶜ) (nhds M) → ∃ δ > 0, ∀ x : ℝ, 0 < |x - a| → |x - a| < δ → |g x| < 1 + |M| := by
  sorry

end OMA.S_mse_1796796
