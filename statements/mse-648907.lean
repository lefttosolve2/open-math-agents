import Mathlib

/-!
# ∑_{k=1}^n 1/√k < 2√n

The question asks to show by induction that `∑_{k=1}^n 1/√k < 2√n` for all `n ∈ ℤ₊`.
Formalized here for natural `n ≥ 1`.

Source: https://math.stackexchange.com/questions/648907
-/

namespace OMA.S_mse_648907

theorem main : ∀ n : ℕ, 1 ≤ n → ∑ k ∈ Finset.Icc 1 n, 1 / Real.sqrt k < 2 * Real.sqrt n := by
  sorry

end OMA.S_mse_648907
