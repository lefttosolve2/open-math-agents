import Mathlib

/-!
# |x|ⁿ/n! ≤ eˣ + e⁻ˣ

The question asks to prove `|x|ⁿ/n! ≤ eˣ + e⁻ˣ` for every `x ∈ ℝ`.
Formalized here for every natural `n`.

Source: https://math.stackexchange.com/questions/4727465
-/

namespace OMA.S_mse_4727465

theorem main : ∀ x : ℝ, ∀ n : ℕ, |x| ^ n / (Nat.factorial n : ℝ) ≤ Real.exp x + Real.exp (-x) := by
  sorry

end OMA.S_mse_4727465
