import Mathlib

/-!
# If conjugation by g equals conjugation by h, then h⁻¹g ∈ Z(G)

The question: `G` is a group, `g, h ∈ G`, `φ_g(x) = gxg⁻¹`; if `φ_g = φ_h`, prove `h⁻¹g ∈ Z(G)`. `φ_g = φ_h` is written pointwise. From `gxg⁻¹ = hxh⁻¹`: `h⁻¹g x = h⁻¹(gxg⁻¹)g = h⁻¹(hxh⁻¹)g = x h⁻¹g`.

Source: https://math.stackexchange.com/questions/4495011
-/

namespace OMA.S_mse_4495011

theorem main : ∀ (G : Type) [Group G] (g h : G), (∀ x : G, g * x * g⁻¹ = h * x * h⁻¹) → h⁻¹ * g ∈ Subgroup.center G := by
  sorry

end OMA.S_mse_4495011
