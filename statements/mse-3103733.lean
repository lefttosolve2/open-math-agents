import Mathlib

/-!
# {a + b√2 : a, b ∈ ℤ} is not cyclic under addition

The question: show that `G = {a + b√2 | a, b ∈ ℤ}` is not cyclic under addition. "Cyclic" is read as: some `g ∈ G` has every element of `G` as an integer multiple. Then `1 = kg` and `√2 = mg`, so `√2 = m/k` would be rational.

Source: https://math.stackexchange.com/questions/3103733
-/

namespace OMA.S_mse_3103733

theorem main : ¬ ∃ g ∈ {x : ℝ | ∃ a b : ℤ, x = a + b * Real.sqrt 2}, ∀ x ∈ {x : ℝ | ∃ a b : ℤ, x = a + b * Real.sqrt 2}, ∃ k : ℤ, x = k * g := by
  sorry

end OMA.S_mse_3103733
