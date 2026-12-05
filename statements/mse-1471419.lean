import Mathlib

/-!
# f(a, b) = 2^a (2b + 1) - 1 maps ℕ × ℕ onto ℕ

The question asks to show that `f : ℕ × ℕ → ℕ`, `f(a, b) = 2^a (2b + 1) - 1`, is surjective (with `ℕ` containing `0`).
Formalized here as: every natural `n` equals `2^a (2b + 1) - 1` for some naturals `a, b`.

Source: https://math.stackexchange.com/questions/1471419
-/

namespace OMA.S_mse_1471419

theorem main : ∀ n : ℕ, ∃ a b : ℕ, 2 ^ a * (2 * b + 1) - 1 = n := by
  sorry

end OMA.S_mse_1471419
