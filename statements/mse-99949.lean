import Mathlib

/-!
# xy a unit forces x, y units in a commutative ring, but not in every ring

The question: if `xy` is a unit, must `x` and `y` be units? Stated in two parts: in every commutative ring, `xy` a unit implies `x` and `y` are units; and there is a (non-commutative) ring with elements `x, y` such that `xy` is a unit but `x` is not. Example: in the ring of `ℤ`-linear maps on sequences `ℕ → ℤ`, let `x` be the left shift `g ↦ (n ↦ g(n + 1))` and `y` the map `g ↦ (n ↦ g(n − 1))` (truncated subtraction); then `xy = 1`, but `x` is not injective, so not a unit.

Source: https://math.stackexchange.com/questions/99949
-/

namespace OMA.S_mse_99949

theorem main : (∀ (R : Type) [CommRing R] (x y : R), IsUnit (x * y) → IsUnit x ∧ IsUnit y) ∧ ∃ (R : Type) (_ : Ring R) (x y : R), IsUnit (x * y) ∧ ¬ IsUnit x := by
  sorry

end OMA.S_mse_99949
