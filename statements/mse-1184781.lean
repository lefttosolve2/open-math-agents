import Mathlib

/-!
# |a+b|^p <= 2^p (|a|^p + |b|^p) for p >= 1

The question asks to prove `|a+b|^p ≤ 2^p (|a|^p + |b|^p)` for real `a, b` and `1 ≤ p < ∞`.
Formalized here with real `p ≥ 1` and real powers (`Real.rpow`).

Source: https://math.stackexchange.com/questions/1184781
-/

namespace OMA.S_mse_1184781

theorem main : ∀ a b p : ℝ, 1 ≤ p → |a + b| ^ p ≤ 2 ^ p * (|a| ^ p + |b| ^ p) := by
  sorry

end OMA.S_mse_1184781
