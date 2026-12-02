import Mathlib

/-!
# The sequence a(n+1) = sqrt(2 + a(n)) starting at sqrt 2 is bounded above by 2

The question asks for an induction proof that the sequence `a(1) = sqrt 2`, `a(n+1) = sqrt(2 + a(n))` is
bounded above.
Formalized here: for such a real sequence, `a n < 2` for every `n`.

Source: https://math.stackexchange.com/questions/1285918
-/

namespace OMA.S_mse_1285918

theorem main : ∀ a : ℕ → ℝ, a 0 = Real.sqrt 2 → (∀ n, a (n + 1) = Real.sqrt (2 + a n)) → ∀ n, a n < 2 := by
  sorry

end OMA.S_mse_1285918
