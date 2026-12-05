import Mathlib

/-!
# x + 1/x ∈ ℕ implies xⁿ + 1/xⁿ ∈ ℕ

The question: if `x + 1/x` is a natural number, show that `xⁿ + 1/xⁿ` is a natural number for all `n ∈ ℕ`. Formalized for real `x ≠ 0`.

Source: https://math.stackexchange.com/questions/119874
-/

namespace OMA.S_mse_119874

theorem main : ∀ x : ℝ, x ≠ 0 → (∃ m : ℕ, x + 1 / x = m) → ∀ n : ℕ, ∃ k : ℕ, x ^ n + 1 / x ^ n = k := by
  sorry

end OMA.S_mse_119874
