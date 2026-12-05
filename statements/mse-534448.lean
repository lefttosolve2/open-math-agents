import Mathlib

/-!
# a + b, ab ∈ ℤ ⟹ aⁿ + bⁿ ∈ ℤ and (aⁿ − bⁿ)/(a − b) ∈ ℤ

The question: let `a, b` be real numbers such that `a + b` and `ab` are integers. (a) Prove that `aⁿ + bⁿ` is an integer for every natural number `n`. (b) If `a ≠ b`, prove that `(aⁿ − bⁿ)/(a − b)` is an integer for every positive integer `n`.

Source: https://math.stackexchange.com/questions/534448
-/

namespace OMA.S_mse_534448

theorem main : ∀ a b : ℝ, (∃ s : ℤ, a + b = s) → (∃ p : ℤ, a * b = p) → (∀ n : ℕ, ∃ m : ℤ, a ^ n + b ^ n = m) ∧ (a ≠ b → ∀ n : ℕ, 1 ≤ n → ∃ m : ℤ, (a ^ n - b ^ n) / (a - b) = m) := by
  sorry

end OMA.S_mse_534448
