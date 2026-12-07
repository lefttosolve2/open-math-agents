import Mathlib

/-!
# Nested closed intervals with lengths → 0 meet in exactly one point

The question: `D_n = [a_n, b_n]` with `b_n − a_n > 0`, `D_1 ⊃ D_2 ⊃ ⋯`, and `b_n − a_n → 0`; prove there is exactly one `p ∈ ℝ` with `p ∈ ⋂ D_n`. The point is `sup a_n`; two common points are within `b_n − a_n` of each other for every `n`.

Source: https://math.stackexchange.com/questions/2909352
-/

namespace OMA.S_mse_2909352

theorem main : ∀ a b : ℕ → ℝ, (∀ n, a n < b n) → (∀ n, Set.Icc (a (n + 1)) (b (n + 1)) ⊆ Set.Icc (a n) (b n)) → Filter.Tendsto (fun n => b n - a n) Filter.atTop (nhds 0) → ∃! p : ℝ, ∀ n, p ∈ Set.Icc (a n) (b n) := by
  sorry

end OMA.S_mse_2909352
