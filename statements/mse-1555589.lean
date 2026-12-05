import Mathlib

/-!
# Conjugation g -> h^{-1} g h is an automorphism

The question asks to show that `f(g) = h⁻¹ g h` is an automorphism of `G`.
Formalized here: for every `h` in a group `G` there is a group isomorphism `f : G ≃* G` with `f g = h⁻¹ * g * h` for all `g`.

Source: https://math.stackexchange.com/questions/1555589
-/

namespace OMA.S_mse_1555589

theorem main : ∀ (G : Type) [Group G] (h : G), ∃ f : G ≃* G, ∀ g, f g = h⁻¹ * g * h := by
  sorry

end OMA.S_mse_1555589
