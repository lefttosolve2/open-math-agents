import Mathlib

/-!
# A symmetric, transitive relation whose domain is all of A is reflexive

The question: prove that if `R` is a symmetric, transitive relation on `A` and the domain of `R` is `A`, then `R` is reflexive on `A`. For `x`, pick `y` with `xRy`; then `yRx` by symmetry and `xRx` by transitivity.

Source: https://math.stackexchange.com/questions/1841228
-/

namespace OMA.S_mse_1841228

theorem main : ∀ (A : Type) (R : A → A → Prop), (∀ x y, R x y → R y x) → (∀ x y z, R x y → R y z → R x z) → (∀ x, ∃ y, R x y) → ∀ x, R x x := by
  sorry

end OMA.S_mse_1841228
