import Mathlib

/-!
# If a ≠ b in a group then a² ≠ b² or a³ ≠ b³

The question: prove that if `a` and `b` are distinct elements of a group `G`, then `a² ≠ b²` or `a³ ≠ b³`. If both were equal, `a = a³(a²)⁻¹ = b³(b²)⁻¹ = b`.

Source: https://math.stackexchange.com/questions/310449
-/

namespace OMA.S_mse_310449

theorem main : ∀ (G : Type*) [Group G] (a b : G), a ≠ b → a ^ 2 ≠ b ^ 2 ∨ a ^ 3 ≠ b ^ 3 := by
  sorry

end OMA.S_mse_310449
