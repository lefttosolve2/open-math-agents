import Mathlib

/-!
# If A ≤ B elementwise, then sup A = inf B iff for every δ > 0 some x ∈ A, y ∈ B have x + δ > y

The question: `A, B ⊆ ℝ` are nonempty with `x ≤ y` for all `x ∈ A`, `y ∈ B`; prove `sup A = inf B` iff for each `δ > 0` there are `x ∈ A`, `y ∈ B` with `x + δ > y` (the question’s `inf A` is a typo for `inf B`). `sup A ≤ inf B` always. (⇒) pick `x > sup A − δ/2` and `y < inf B + δ/2`. (⇐) if `sup A < inf B`, take `δ = inf B − sup A`: then `x + δ ≤ inf B ≤ y`.

Source: https://math.stackexchange.com/questions/1865057
-/

namespace OMA.S_mse_1865057

theorem main : ∀ A B : Set ℝ, A.Nonempty → B.Nonempty → (∀ x ∈ A, ∀ y ∈ B, x ≤ y) → (sSup A = sInf B ↔ ∀ δ > 0, ∃ x ∈ A, ∃ y ∈ B, y < x + δ) := by
  sorry

end OMA.S_mse_1865057
