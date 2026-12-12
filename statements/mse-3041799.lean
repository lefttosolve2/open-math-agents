import Mathlib

/-!
# If ab − ba = c, bc − cb = a, ca − ac = b, then a² + b² + c² commutes with a, b, c

The question: in a ring, `ab − ba = c`, `bc − cb = a`, `ca − ac = b`; prove that `a² + b² + c²` commutes with `a`, `b` and `c`. With `S = a² + b² + c²`, `Sa − aS = b(ba − ab) + (ba − ab)b + c(ca − ac) + (ca − ac)c = −bc − cb + cb + bc = 0`, and likewise for `b` and `c`.

Source: https://math.stackexchange.com/questions/3041799
-/

namespace OMA.S_mse_3041799

theorem main : ∀ (R : Type*) [Ring R] (a b c : R), a * b - b * a = c → b * c - c * b = a → c * a - a * c = b → Commute (a ^ 2 + b ^ 2 + c ^ 2) a ∧ Commute (a ^ 2 + b ^ 2 + c ^ 2) b ∧ Commute (a ^ 2 + b ^ 2 + c ^ 2) c := by
  sorry

end OMA.S_mse_3041799
