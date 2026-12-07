import Mathlib

/-!
# If |xₙ₊₁ − xₙ| ≤ C|xₙ − xₙ₋₁| with 0 < C < 1, then (xₙ) is Cauchy

The question: let `(xₙ)` be a sequence with a constant `0 < C < 1` such that `|xₙ₊₁ − xₙ| ≤ C|xₙ − xₙ₋₁|`; prove that `(xₙ)` is Cauchy. The sequence is indexed from `0` and the inequality is stated for every index where it makes sense. By induction `|xₙ₊₁ − xₙ| ≤ |x₁ − x₀|Cⁿ`, and consecutive distances bounded by a geometric sequence give a Cauchy sequence.

Source: https://math.stackexchange.com/questions/2823176
-/

namespace OMA.S_mse_2823176

theorem main : ∀ (x : ℕ → ℝ) (C : ℝ), 0 < C → C < 1 → (∀ n, |x (n + 2) - x (n + 1)| ≤ C * |x (n + 1) - x n|) → CauchySeq x := by
  sorry

end OMA.S_mse_2823176
