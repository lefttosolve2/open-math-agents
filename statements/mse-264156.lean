import Mathlib

/-!
# (p+q)^m <= p^m + q^m for 0 <= m <= 1

The question asks to prove `(p+q)^m ≤ p^m + q^m` for positive `p, q` and `0 ≤ m ≤ 1`.
Formalized here for real `p, q > 0` and real `m ∈ [0, 1]`, with real powers.

Source: https://math.stackexchange.com/questions/264156
-/

namespace OMA.S_mse_264156

theorem main : ∀ p q m : ℝ, 0 < p → 0 < q → 0 ≤ m → m ≤ 1 → (p + q) ^ m ≤ p ^ m + q ^ m := by
  sorry

end OMA.S_mse_264156
