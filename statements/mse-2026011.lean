import Mathlib

/-!
# prod_(k=1)^n cos(x/2^k) = sin x / (2^n sin(x/2^n))

The question asks to prove by induction that `∏_{k=1}^{n} cos(x/2^k) = sin x / (2^n sin(x/2^n))`.
Formalized here for real `x` and natural `n` with `sin(x/2^n) ≠ 0`, so that the right side is defined.

Source: https://math.stackexchange.com/questions/2026011
-/

namespace OMA.S_mse_2026011

theorem main : ∀ (x : ℝ) (n : ℕ), Real.sin (x / 2 ^ n) ≠ 0 → ∏ k ∈ Finset.Icc 1 n, Real.cos (x / 2 ^ k) = Real.sin x / (2 ^ n * Real.sin (x / 2 ^ n)) := by
  sorry

end OMA.S_mse_2026011
