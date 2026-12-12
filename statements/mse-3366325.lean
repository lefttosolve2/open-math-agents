import Mathlib

/-!
# sqrt(n!) > n/2 for all n >= 1

The question asks to prove `√(n!) > n/2` for all `n ≥ 1`.
Formalized here over `ℝ` for every natural `n ≥ 1`.

Source: https://math.stackexchange.com/questions/3366325
-/

namespace OMA.S_mse_3366325

theorem main : ∀ n : ℕ, 1 ≤ n → (n : ℝ) / 2 < Real.sqrt (Nat.factorial n) := by
  sorry

end OMA.S_mse_3366325
