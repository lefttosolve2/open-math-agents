import Mathlib

/-!
# (‖u + v‖ + ‖u − v‖)/2 ≤ ‖u‖ + ‖v‖

The question: show `(‖u + v‖ + ‖u − v‖)/2 ≤ ‖u‖ + ‖v‖`. Stated in any normed additive group. The triangle inequality gives `‖u + v‖ ≤ ‖u‖ + ‖v‖` and `‖u − v‖ ≤ ‖u‖ + ‖v‖`; average them.

Source: https://math.stackexchange.com/questions/1793942
-/

namespace OMA.S_mse_1793942

theorem main : ∀ (E : Type) [NormedAddCommGroup E] (u v : E), (‖u + v‖ + ‖u - v‖) / 2 ≤ ‖u‖ + ‖v‖ := by
  sorry

end OMA.S_mse_1793942
