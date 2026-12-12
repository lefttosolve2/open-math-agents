import Mathlib

/-!
# sec 2x + tan 2x = (cos x + sin x)/(cos x − sin x)

The question: prove the identity `sec 2x + tan 2x ≡ (cos x + sin x)/(cos x − sin x)`. Here `sec 2x = 1/cos 2x`; the hypothesis `cos 2x ≠ 0` is added so that both sides are defined (it also gives `cos x − sin x ≠ 0`).

Source: https://math.stackexchange.com/questions/1933994
-/

namespace OMA.S_mse_1933994

theorem main : ∀ x : ℝ, Real.cos (2 * x) ≠ 0 → 1 / Real.cos (2 * x) + Real.tan (2 * x) = (Real.cos x + Real.sin x) / (Real.cos x - Real.sin x) := by
  sorry

end OMA.S_mse_1933994
