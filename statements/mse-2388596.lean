import Mathlib

/-!
# e^{−x}xⁿ is bounded on [0, ∞) and ∫₀^∞ e^{−x}xⁿ dx exists

The question: show `e^{−x}xⁿ` is bounded on `[0, ∞)` for every positive integer `n`, and hence that `∫₀^∞ e^{−x}xⁿ dx` exists. The bound is `n!`, from `xⁿ/n! ≤ eˣ`. Existence of the integral is stated as integrability on `(0, ∞)`; it is the Gamma integral at `n + 1`.

Source: https://math.stackexchange.com/questions/2388596
-/

namespace OMA.S_mse_2388596

theorem main : ∀ n : ℕ, 1 ≤ n → (∃ M : ℝ, ∀ x : ℝ, 0 ≤ x → Real.exp (-x) * x ^ n ≤ M) ∧ MeasureTheory.IntegrableOn (fun x : ℝ => Real.exp (-x) * x ^ n) (Set.Ioi 0) := by
  sorry

end OMA.S_mse_2388596
