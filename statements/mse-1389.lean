import Mathlib

/-!
# nᵃ + nᵇ = nᶜ has infinitely many solutions for n = 2 and none for n ≥ 3

The question: show that `nᵃ + nᵇ = nᶜ` (`a, b, c, n` positive integers) has infinitely many solutions when `n = 2` and none when `n ≥ 3`. Stated as: `2ᵏ⁺¹ + 2ᵏ⁺¹ = 2ᵏ⁺²` for every `k`, and for `n ≥ 3` there is no solution in natural exponents at all (zero exponents included). With `a ≤ b`, `c > a` and `1 + nᵇ⁻ᵃ = nᶜ⁻ᵃ`; if `b > a` then `n ∣ 1`, and if `b = a` then `nᶜ⁻ᵃ = 2`.

Source: https://math.stackexchange.com/questions/1389
-/

namespace OMA.S_mse_1389

theorem main : (∀ k : ℕ, 2 ^ (k + 1) + 2 ^ (k + 1) = 2 ^ (k + 2)) ∧ ∀ n a b c : ℕ, 3 ≤ n → n ^ a + n ^ b ≠ n ^ c := by
  sorry

end OMA.S_mse_1389
