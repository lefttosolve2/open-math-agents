import Mathlib

/-!
# If sup A ∉ A, every interval (sup A − ε, sup A) has infinitely many points of A

The question: let `A ⊆ ℝ` be nonempty and bounded with `α = sup A ∉ A`; prove that for every `ε > 0` the interval `(α − ε, α)` contains infinitely many points of `A`. Only boundedness above is used. If the set `S = A ∩ (α − ε, α)` were finite, take `c = max S` (or `c = α − ε` if `S` is empty); then `c < α`, so some `a ∈ A` has `a > c`, and `a < α` because `α ∉ A`, so `a ∈ S` with `a > c`.

Source: https://math.stackexchange.com/questions/2169797
-/

namespace OMA.S_mse_2169797

theorem main : ∀ A : Set ℝ, A.Nonempty → BddAbove A → sSup A ∉ A → ∀ ε : ℝ, 0 < ε → (A ∩ Set.Ioo (sSup A - ε) (sSup A)).Infinite := by
  sorry

end OMA.S_mse_2169797
