import Mathlib

/-!
# If (ab)³ = a³b³ for all a, b, the cubes form a normal subgroup

The question: let `G` be a group with `(ab)³ = a³b³` for all `a, b`; prove that `H = {x³ : x ∈ G}` is a normal subgroup. `H` is closed under products by the hypothesis, contains `1 = 1³`, is closed under inverses since `(x³)⁻¹ = (x⁻¹)³`, and `g x³ g⁻¹ = (g x g⁻¹)³`.

Source: https://math.stackexchange.com/questions/2701922
-/

namespace OMA.S_mse_2701922

theorem main : ∀ (G : Type) [Group G], (∀ a b : G, (a * b) ^ 3 = a ^ 3 * b ^ 3) → ∃ H : Subgroup G, (H : Set G) = {y | ∃ x : G, y = x ^ 3} ∧ H.Normal := by
  sorry

end OMA.S_mse_2701922
