import Mathlib

/-!
# If n is a perfect square, n+2 is not a perfect square

The question asks for a proof that if `n` is a perfect square then `n + 2` is not a perfect square.
Formalized here: for natural numbers `m` and `n` with `n = m ^ 2`, there is no natural `k` with `n + 2 = k ^ 2`.

Source: https://math.stackexchange.com/questions/201315
-/

namespace OMA.S_mse_201315

theorem main : ∀ m n : ℕ, n = m ^ 2 → ¬ ∃ k : ℕ, n + 2 = k ^ 2 := by
  sorry

end OMA.S_mse_201315
