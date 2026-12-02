import Mathlib

/-!
# Every Boolean ring is commutative

The question asks how to show that every Boolean ring (a ring with `a^2 = a` for every `a`) is commutative.
Formalized here: for a ring `R` in which `a * a = a` for every `a`, `a * b = b * a` for all `a b`.

Source: https://math.stackexchange.com/questions/10274
-/

namespace OMA.S_mse_10274

theorem main : ∀ (R : Type) [Ring R], (∀ a : R, a * a = a) → ∀ a b : R, a * b = b * a := by
  sorry

end OMA.S_mse_10274
