import Mathlib

/-!
# If a² = e and a⁻¹x²a = x³, then x has order 5

The question: let `x ∈ G` with `a⁻¹x²a = x³` for some self-inverse `a`; prove that `x` has order `5`. Stated with the added hypothesis `x ≠ e` (for `x = e` the order is `1`). Conjugation `c(y) = a⁻¹ya` is a homomorphism with `c(c(y)) = y` because `a² = e`. So `x⁴ = c(c(x⁴)) = c(c(x²)²) = c(x⁶) = c(x²)³ = x⁹`, hence `x⁵ = e`, and the order of `x ≠ e` divides the prime `5`.

Source: https://math.stackexchange.com/questions/1249730
-/

namespace OMA.S_mse_1249730

theorem main : ∀ (G : Type) [Group G] (a x : G), a * a = 1 → a⁻¹ * x ^ 2 * a = x ^ 3 → x ≠ 1 → orderOf x = 5 := by
  sorry

end OMA.S_mse_1249730
