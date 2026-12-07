import Mathlib

/-!
# C_G(x⁻¹ax) = x⁻¹C_G(a)x

The question: if `G` is a group and `x, a ∈ G`, prove `C_G(x⁻¹ax) = x⁻¹C_G(a)x`, where `C_G` is the centralizer. The centralizer is written as the set of elements commuting with the given one, and `x⁻¹C_G(a)x` as its image under `y ↦ x⁻¹yx`. `g` commutes with `x⁻¹ax` iff `xgx⁻¹` commutes with `a`.

Source: https://math.stackexchange.com/questions/3224727
-/

namespace OMA.S_mse_3224727

theorem main : ∀ (G : Type*) [Group G] (x a : G), {g : G | g * (x⁻¹ * a * x) = x⁻¹ * a * x * g} = (fun y => x⁻¹ * y * x) '' {g : G | g * a = a * g} := by
  sorry

end OMA.S_mse_3224727
