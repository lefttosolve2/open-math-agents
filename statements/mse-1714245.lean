import Mathlib

/-!
# If ab² = b³a and a² = 1, then b has order 5

The question: assuming `ab² = b³a` and `a² = 1`, prove that the order of `b` is `5`. Stated in a group with the added hypothesis `b ≠ 1` (`b = 1` satisfies both relations). With `x = aba`: `x² = ab²a = b³` and `x³ = ab³a = a(ab²a)a = b²`, so `b⁹ = x⁶ = b⁴`, i.e. `b⁵ = 1`; `5` is prime and `b ≠ 1`.

Source: https://math.stackexchange.com/questions/1714245
-/

namespace OMA.S_mse_1714245

theorem main : ∀ (G : Type) [Group G] (a b : G), a * b ^ 2 = b ^ 3 * a → a ^ 2 = 1 → b ≠ 1 → orderOf b = 5 := by
  sorry

end OMA.S_mse_1714245
