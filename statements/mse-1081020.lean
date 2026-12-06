import Mathlib

/-!
# If (a, b) = (1), then (a², b²) = (1)

The question: show that if the ideal `(a, b)` is the whole ring, then so is `(a², b²)`. Stated for a commutative ring. From `ua + vb = 1`, cubing gives `1 = a²(u³a + 3u²vb) + b²(3uv²a + v³b)`.

Source: https://math.stackexchange.com/questions/1081020
-/

namespace OMA.S_mse_1081020

theorem main : ∀ (R : Type) [CommRing R] (a b : R), Ideal.span {a, b} = ⊤ → Ideal.span {a ^ 2, b ^ 2} = ⊤ := by
  sorry

end OMA.S_mse_1081020
