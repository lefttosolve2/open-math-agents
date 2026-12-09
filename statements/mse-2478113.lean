import Mathlib

/-!
# With x ⊙ y = x + y + xy, the n-fold product x ⊙ x ⊙ ⋯ ⊙ x equals (1+x)ⁿ − 1

The question: with `x ⊙ y = x + y + xy`, prove that `x ⊙ x ⊙ ⋯ ⊙ x` (`n` copies) equals `(1 + x)ⁿ − 1` for every `n ∈ ℕ` and real `x ≠ −1`. The `n`-fold product is written as `n − 1` applications of `y ↦ x ⊙ y` to `x`, for `n ≥ 1`. The restriction `x ≠ −1` is not needed and is dropped. Induction on `n`: `x ⊙ ((1+x)ⁿ − 1) = (1+x)ⁿ⁺¹ − 1`.

Source: https://math.stackexchange.com/questions/2478113
-/

namespace OMA.S_mse_2478113

theorem main : ∀ (x : ℝ) (n : ℕ), 1 ≤ n → (fun y => x + y + x * y)^[n - 1] x = (1 + x) ^ n - 1 := by
  sorry

end OMA.S_mse_2478113
