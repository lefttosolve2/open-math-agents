import Mathlib

/-!
# If aH = bH then Ha⁻¹ = Hb⁻¹

The question: `H` is a subgroup of `G` and `a, b ∈ G`. If `aH = bH`, then `Ha⁻¹ = Hb⁻¹`: prove or find a counterexample. It is true. The coset `aH` is written as the image of `H` under `x ↦ a * x`, and `Ha⁻¹` as the image under `x ↦ x * a⁻¹`.

Source: https://math.stackexchange.com/questions/9939
-/

namespace OMA.S_mse_9939

theorem main : ∀ (G : Type*) [Group G] (H : Subgroup G) (a b : G), (fun x => a * x) '' (H : Set G) = (fun x => b * x) '' (H : Set G) → (fun x => x * a⁻¹) '' (H : Set G) = (fun x => x * b⁻¹) '' (H : Set G) := by
  sorry

end OMA.S_mse_9939
