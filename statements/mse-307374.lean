import Mathlib

/-!
# xyx = y³ for all y forces x² = e and y⁸ = e

The question: let `G` be a group and `x ∈ G` such that `xyx = y³` for every `y ∈ G`. Prove that `x² = e` and `y⁸ = e` for all `y ∈ G`. Taking `y = e` gives `x² = e`; then `y = x(xyx)x = xy³x = y⁹`.

Source: https://math.stackexchange.com/questions/307374
-/

namespace OMA.S_mse_307374

theorem main : ∀ (G : Type*) [Group G] (x : G), (∀ y : G, x * y * x = y ^ 3) → x ^ 2 = 1 ∧ ∀ y : G, y ^ 8 = 1 := by
  sorry

end OMA.S_mse_307374
