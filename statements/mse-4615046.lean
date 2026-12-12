import Mathlib

/-!
# If r³ > 2, then (r − h)³ > 2 for some h > 0

The question: prove with high-school algebra that `r³ > 2` gives an `h > 0` with `(r − h)³ > 2`. Here `r > 0`; take `h = (r³ − 2)/(6r²)`. Then `h ≤ 3r`, so `3rh² − h³ ≥ 0` and `(r − h)³ ≥ r³ − 3r²h = r³ − (r³ − 2)/2 = (r³ + 2)/2 > 2`.

Source: https://math.stackexchange.com/questions/4615046
-/

namespace OMA.S_mse_4615046

theorem main : ∀ r : ℝ, r ^ 3 > 2 → ∃ h : ℝ, h > 0 ∧ (r - h) ^ 3 > 2 := by
  sorry

end OMA.S_mse_4615046
