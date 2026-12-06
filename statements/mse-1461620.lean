import Mathlib

/-!
# If R is reflexive and transitive then R ∩ R⁻¹ is an equivalence relation

The question: let `R` be a reflexive and transitive relation on `X`; show `R ∩ R⁻¹` is an equivalence relation on `X`. Stated for a relation `R : X → X → Prop`, with `R ∩ R⁻¹` the relation `R x y ∧ R y x`. Reflexivity and symmetry are immediate; transitivity applies transitivity of `R` in each direction.

Source: https://math.stackexchange.com/questions/1461620
-/

namespace OMA.S_mse_1461620

theorem main : ∀ (X : Type) (R : X → X → Prop), (∀ x, R x x) → (∀ x y z, R x y → R y z → R x z) → Equivalence (fun x y => R x y ∧ R y x) := by
  sorry

end OMA.S_mse_1461620
