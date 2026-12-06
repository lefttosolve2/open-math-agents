import Mathlib

/-!
# If sup A < sup B, some element of B is an upper bound of A

The question: for `A, B ⊆ ℝ`, `sup A < sup B` implies there is an upper bound of `A` in `B`. The question assumes both suprema exist; only `A` bounded above and `B` nonempty are used. Since `sup A < sup B`, some `b ∈ B` exceeds `sup A`, and then `a ≤ sup A < b` for every `a ∈ A`.

Source: https://math.stackexchange.com/questions/2270546
-/

namespace OMA.S_mse_2270546

theorem main : ∀ A B : Set ℝ, BddAbove A → B.Nonempty → sSup A < sSup B → ∃ b ∈ B, ∀ a ∈ A, a ≤ b := by
  sorry

end OMA.S_mse_2270546
