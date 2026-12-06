import Mathlib

/-!
# The set of functions ℕ → {0, 1} is uncountable

The question: show by contradiction that the set of all functions from `ℕ` to `{0, 1}` is uncountable. Stated with `Bool` for `{0, 1}`. If it were countable, some `f : ℕ → (ℕ → Bool)` would be onto; the diagonal function `k ↦ ¬f(k)(k)` would equal some `f(n)`, giving `f(n)(n) = ¬f(n)(n)`.

Source: https://math.stackexchange.com/questions/1307247
-/

namespace OMA.S_mse_1307247

theorem main : ¬ Countable (ℕ → Bool) := by
  sorry

end OMA.S_mse_1307247
