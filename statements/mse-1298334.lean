import Mathlib

/-!
# g ∘ f one-one does not force both f and g one-one

The question: prove or disprove that if `g ∘ f` is one-one then both `f` and `g` are one-one. Disproved with `f, g : ℕ → ℕ`, `f(n) = 2n` and `g(n) = ⌊n/2⌋`: `g(f(n)) = n` is one-one, but `g(0) = g(1) = 0`.

Source: https://math.stackexchange.com/questions/1298334
-/

namespace OMA.S_mse_1298334

theorem main : ¬ ∀ f g : ℕ → ℕ, Function.Injective (g ∘ f) → Function.Injective f ∧ Function.Injective g := by
  sorry

end OMA.S_mse_1298334
