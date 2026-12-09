import Mathlib

/-!
# If axb = cxd always implies ab = cd, the group is abelian

The question: suppose `G` is a group such that for all elements, `axb = cxd` implies `ab = cd`. Prove that `G` is abelian. Take `x = b⁻¹`: `a b⁻¹ b = a = b b⁻¹ a`, so `ab = ba`.

Source: https://math.stackexchange.com/questions/500530
-/

namespace OMA.S_mse_500530

theorem main : ∀ (G : Type*) [Group G], (∀ a b c d x : G, a * x * b = c * x * d → a * b = c * d) → ∀ a b : G, a * b = b * a := by
  sorry

end OMA.S_mse_500530
