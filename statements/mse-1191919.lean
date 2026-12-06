import Mathlib

/-!
# For a homomorphism f, f⁻¹(f(U)) = U·ker f

The question: if `f : G → H` is a group homomorphism, show that `f⁻¹(f(U)) = U·ker(f)`. Stated for a subgroup `U` of `G`. If `f(g) = f(u)` with `u ∈ U`, then `g = u·(u⁻¹g)` with `u⁻¹g ∈ ker f`; conversely `f(uk) = f(u)`.

Source: https://math.stackexchange.com/questions/1191919
-/

namespace OMA.S_mse_1191919

theorem main : ∀ (G H : Type) [Group G] [Group H] (f : G →* H) (U : Subgroup G), f ⁻¹' (f '' (U : Set G)) = {g | ∃ u ∈ U, ∃ k ∈ f.ker, g = u * k} := by
  sorry

end OMA.S_mse_1191919
