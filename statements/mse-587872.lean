import Mathlib

/-!
# ∑ (k+2)/(k(k+1)(k+3)) = (1/6)(29/6 - 4/(n+1) - 1/(n+2) - 1/(n+3))

The question: show `3/(1·2·4) + 4/(2·3·5) + ... + (n+2)/(n(n+1)(n+3)) = (1/6)(29/6 - 4/(n+1) - 1/(n+2) - 1/(n+3))` for natural `n ≥ 1`. Formalized over `ℚ`.

Source: https://math.stackexchange.com/questions/587872
-/

namespace OMA.S_mse_587872

theorem main : ∀ n : ℕ, 1 ≤ n → ∑ k ∈ Finset.Icc 1 n, ((k : ℚ) + 2) / ((k : ℚ) * ((k : ℚ) + 1) * ((k : ℚ) + 3)) = 1 / 6 * (29 / 6 - 4 / ((n : ℚ) + 1) - 1 / ((n : ℚ) + 2) - 1 / ((n : ℚ) + 3)) := by
  sorry

end OMA.S_mse_587872
