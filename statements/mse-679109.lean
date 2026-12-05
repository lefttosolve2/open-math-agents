import Mathlib

/-!
# If a = sup B, then a + 1/n is an upper bound of B and a − 1/n is not

The question: let `B ⊆ ℝ` be nonempty with `a = sup B`. Show that for every `n ∈ ℕ`, `a + 1/n` is an upper bound of `B` while `a − 1/n` is not. Stated for `n ≥ 1` with `a` the least upper bound of `B`. Any upper bound is `≥ a > a − 1/n`.

Source: https://math.stackexchange.com/questions/679109
-/

namespace OMA.S_mse_679109

theorem main : ∀ (B : Set ℝ) (a : ℝ), B.Nonempty → IsLUB B a → ∀ n : ℕ, 0 < n → (∀ x ∈ B, x ≤ a + 1 / (n : ℝ)) ∧ ¬ (∀ x ∈ B, x ≤ a - 1 / (n : ℝ)) := by
  sorry

end OMA.S_mse_679109
