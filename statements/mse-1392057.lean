import Mathlib

/-!
# In a ring, a unique left identity is also a right identity

The question: in a ring `R` (not assumed to have a unit), let `e` satisfy `ea = a` for all `a`; if `e` is the only element with this property, is `ae = a` for all `a`? Yes. Stated for non-unital rings: a unique left identity is a right identity. For any `a`, `e + ae − a` is again a left identity, since `(e + ae − a)b = b + aeb − ab = b`; by uniqueness `e + ae − a = e`, so `ae = a`.

Source: https://math.stackexchange.com/questions/1392057
-/

namespace OMA.S_mse_1392057

theorem main : ∀ (R : Type) [NonUnitalRing R] (e : R), (∀ a, e * a = a) → (∀ e' : R, (∀ a, e' * a = a) → e' = e) → ∀ a, a * e = a := by
  sorry

end OMA.S_mse_1392057
