import Mathlib

/-!
# If f(x)f(y) = f(x + y) = f(x) + f(y) on an additively closed set, f vanishes there

The question: is there a function `f` on `ℝ`, or on some infinite subset of `ℝ`, with `f(x)f(y) = f(x + y)` and `f(x) + f(y) = f(x + y)`? Stated for any set `S ⊆ ℝ` closed under addition (so both identities make sense for `x, y ∈ S`; this includes `ℝ` itself): such an `f` is `0` on `S`. With `u = f(x)`, the identities at `(x, x)` and `(2x, 2x)` give `u² = 2u` and `4u² = 4u`, so `u = 0`.

Source: https://math.stackexchange.com/questions/1923437
-/

namespace OMA.S_mse_1923437

theorem main : ∀ (S : Set ℝ) (f : ℝ → ℝ), (∀ x ∈ S, ∀ y ∈ S, x + y ∈ S) → (∀ x ∈ S, ∀ y ∈ S, f x * f y = f (x + y) ∧ f x + f y = f (x + y)) → ∀ x ∈ S, f x = 0 := by
  sorry

end OMA.S_mse_1923437
