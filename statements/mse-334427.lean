import Mathlib

/-!
# The image of ℕ under a function is at most countable

The question asks for a proof that if there is a function `f` from `ℕ` to a set `Y`, then `f(ℕ)` is at
most countable.
Formalized here: for any `f : ℕ → Y`, the range of `f` is countable.

Source: https://math.stackexchange.com/questions/334427
-/

namespace OMA.S_mse_334427

theorem main : ∀ (Y : Type) (f : ℕ → Y), (Set.range f).Countable := by
  sorry

end OMA.S_mse_334427
