import Mathlib

/-!
# If u × v + v × w + w × u = 0, then u, v, w are linearly dependent

The question: show that `u × v + v × w + w × u = 0` implies that `u, v, w ∈ ℝ³` are linearly dependent. Taking the dot product with `w` kills `w · (v × w)` and `w · (w × u)`, so `w · (u × v) = 0`; this triple product is `det[u, v, w]`, so the rows are not independent.

Source: https://math.stackexchange.com/questions/2886758
-/

namespace OMA.S_mse_2886758

theorem main : ∀ u v w : Fin 3 → ℝ, crossProduct u v + crossProduct v w + crossProduct w u = 0 → ¬ LinearIndependent ℝ ![u, v, w] := by
  sorry

end OMA.S_mse_2886758
