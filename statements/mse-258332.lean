import Mathlib

/-!
# Real roots of a real polynomial come in conjugate pairs

The question asks to show `z` is a root of a real polynomial `F` iff `conj z` is.
Formalized here for `p : Polynomial ℝ` and `z : ℂ`.

Source: https://math.stackexchange.com/questions/258332
-/

namespace OMA.S_mse_258332

theorem main : ∀ (p : Polynomial ℝ) (z : ℂ), Polynomial.aeval z p = 0 ↔ Polynomial.aeval ((starRingEnd ℂ) z) p = 0 := by
  sorry

end OMA.S_mse_258332
