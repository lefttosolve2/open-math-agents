import Mathlib

/-!
# 7 is the only prime followed by a cube

The question: is `7` the only prime `p` such that `p + 1` is a perfect cube? Yes: if `p + 1 = n³` then `p = (n − 1)(n² + n + 1)`, and since the second factor exceeds `1`, primality forces `n − 1 = 1`, so `n = 2` and `p = 7`. Stated for natural `n`.

Source: https://math.stackexchange.com/questions/671076
-/

namespace OMA.S_mse_671076

theorem main : ∀ p n : ℕ, p.Prime → p + 1 = n ^ 3 → p = 7 := by
  sorry

end OMA.S_mse_671076
