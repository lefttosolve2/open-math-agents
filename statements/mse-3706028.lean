import Mathlib

/-!
# Pairs of naturals with 121 ∣ x² + y² are those with 11 ∣ x and 11 ∣ y

The question asks for all pairs of natural numbers `(x, y)` such that `121` divides `x² + y²`. They are exactly the pairs with `11 ∣ x` and `11 ∣ y`.
Formalized here as an equality of sets of pairs in `ℕ × ℕ`.

Source: https://math.stackexchange.com/questions/3706028
-/

namespace OMA.S_mse_3706028

theorem main : {p : ℕ × ℕ | 121 ∣ p.1 ^ 2 + p.2 ^ 2} = {p : ℕ × ℕ | 11 ∣ p.1 ∧ 11 ∣ p.2} := by
  sorry

end OMA.S_mse_3706028
