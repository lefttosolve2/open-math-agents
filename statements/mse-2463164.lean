import Mathlib

/-!
# If α, β, γ, δ are the roots of z⁴ − 2z³ + z² + z − 7, then (α² + 1)(β² + 1)(γ² + 1)(δ² + 1) = 58

The question: with `α, β, γ, δ` the roots of `z⁴ − 2z³ + z² + z − 7 = 0`, find `(α² + 1)(β² + 1)(γ² + 1)(δ² + 1)`. Stated over `ℂ`, with "the roots" read as the four roots counted with multiplicity, that is, `z⁴ − 2z³ + z² + z − 7 = (z − α)(z − β)(z − γ)(z − δ)` for every `z`. The value is `58`: since `r² + 1 = (i − r)(−i − r)`, the product is `p(i)·p(−i) = (3i − 7)(−3i − 7) = 58`.

Source: https://math.stackexchange.com/questions/2463164
-/

namespace OMA.S_mse_2463164

theorem main : ∀ a b c d : ℂ, (∀ z : ℂ, z ^ 4 - 2 * z ^ 3 + z ^ 2 + z - 7 = (z - a) * (z - b) * (z - c) * (z - d)) → (a ^ 2 + 1) * (b ^ 2 + 1) * (c ^ 2 + 1) * (d ^ 2 + 1) = 58 := by
  sorry

end OMA.S_mse_2463164
