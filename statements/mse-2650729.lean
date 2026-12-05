import Mathlib

/-!
# Inversion on a commutative group is an isomorphism

The question asks to prove or disprove: for a commutative group `G`, the map `f(a) = a⁻¹` is an isomorphism `G → G`.
Formalized here: for every commutative group `G` there is a group isomorphism `e : G ≃* G` with `e a = a⁻¹` for all `a`.

Source: https://math.stackexchange.com/questions/2650729
-/

namespace OMA.S_mse_2650729

theorem main : ∀ (G : Type) [CommGroup G], ∃ e : G ≃* G, ∀ a, e a = a⁻¹ := by
  sorry

end OMA.S_mse_2650729
