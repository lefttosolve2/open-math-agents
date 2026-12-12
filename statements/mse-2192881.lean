import Mathlib

/-!
# If x⁹ = e and x¹¹ = e in a group, then x = e

The question: prove that an element `x` of a group with `x⁹ = e` and `x¹¹ = e` is `e`. Since `55 = 5·11`, `x⁵⁵ = e`; since `54 = 6·9`, `x⁵⁴ = e`; so `x = x⁵⁵ (x⁵⁴)⁻¹ = e`.

Source: https://math.stackexchange.com/questions/2192881
-/

namespace OMA.S_mse_2192881

theorem main : ∀ (G : Type) [Group G] (x : G), x ^ 9 = 1 → x ^ 11 = 1 → x = 1 := by
  sorry

end OMA.S_mse_2192881
