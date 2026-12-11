import Mathlib

/-!
# If aₙ ≤ bₙ for even n and bₙ ≤ aₙ for odd n, the limits agree

The question: `a_n`, `b_n` are convergent sequences with `a_n ≤ b_n` for each even `n` and `b_n ≤ a_n` for each odd `n`; prove `lim b_n = lim a_n`. Stated for real sequences with limits `A`, `B`. Along the even indices `A ≤ B`, along the odd indices `B ≤ A`.

Source: https://math.stackexchange.com/questions/1538395
-/

namespace OMA.S_mse_1538395

theorem main : ∀ (a b : ℕ → ℝ) (A B : ℝ), Filter.Tendsto a Filter.atTop (nhds A) → Filter.Tendsto b Filter.atTop (nhds B) → (∀ n, Even n → a n ≤ b n) → (∀ n, Odd n → b n ≤ a n) → B = A := by
  sorry

end OMA.S_mse_1538395
