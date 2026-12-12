import Mathlib

/-!
# If (ab)ⁱ = aⁱbⁱ for three consecutive i, then G is abelian

The question: if `(ab)ⁱ = aⁱbⁱ` for all `a, b ∈ G` and three consecutive integers `i`, show that `G` is abelian. Stated for consecutive natural numbers `i, i + 1, i + 2`. Consecutive exponents `n, n + 1` give `bⁿa = abⁿ`; applying this for `n = i` and `n = i + 1` gives `bab^i = abb^i`, so `ba = ab`.

Source: https://math.stackexchange.com/questions/1108950
-/

namespace OMA.S_mse_1108950

theorem main : ∀ (G : Type) [Group G] (i : ℕ), (∀ a b : G, (a * b) ^ i = a ^ i * b ^ i) → (∀ a b : G, (a * b) ^ (i + 1) = a ^ (i + 1) * b ^ (i + 1)) → (∀ a b : G, (a * b) ^ (i + 2) = a ^ (i + 2) * b ^ (i + 2)) → ∀ a b : G, a * b = b * a := by
  sorry

end OMA.S_mse_1108950
