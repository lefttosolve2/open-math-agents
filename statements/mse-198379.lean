import Mathlib

/-!
# There are functions f, g with f ∘ g bijective and neither f nor g bijective

The question: give an explicit example of functions `f` and `g` with `f ∘ g` bijective but neither `f` nor `g` bijective. Stated with `f, g : ℕ → ℕ`: take `g(n) = n + 1` and `f(n) = n − 1` (truncated subtraction). Then `f ∘ g` is the identity, `f(0) = f(1)` so `f` is not injective, and `0` is not a value of `g`.

Source: https://math.stackexchange.com/questions/198379
-/

namespace OMA.S_mse_198379

theorem main : ∃ f g : ℕ → ℕ, Function.Bijective (f ∘ g) ∧ ¬ Function.Bijective f ∧ ¬ Function.Bijective g := by
  sorry

end OMA.S_mse_198379
