import Mathlib

/-!
# Strictly increasing multiplicative f on N with f(2) = 2 is the identity

The question asks for all `f : ℕ → ℕ` with `f(2) = 2`, `f(mn) = f(m)f(n)` and `f(m) < f(n)` for `m < n`.
Formalized here on `ℕ` including `0` (the conditions force `f(0) = 0`, so this matches the positive-integer reading): such `f` are exactly the identity.

Source: https://math.stackexchange.com/questions/3793107
-/

namespace OMA.S_mse_3793107

theorem main : ∀ f : ℕ → ℕ, (f 2 = 2 ∧ (∀ m n : ℕ, f (m * n) = f m * f n) ∧ StrictMono f) ↔ f = id := by
  sorry

end OMA.S_mse_3793107
