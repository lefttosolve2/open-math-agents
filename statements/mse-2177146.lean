import Mathlib

/-!
# Right-cancellable test on maps implies injective

The question asks: if `f : B → C` is such that `f ∘ g = f ∘ h` implies `g = h` for all maps `g h : A → B`, prove `f` is injective.
Formalized here: if that cancellation holds for every type `A`, then `f` is injective.

Source: https://math.stackexchange.com/questions/2177146
-/

namespace OMA.S_mse_2177146

theorem main : ∀ (B C : Type) (f : B → C), (∀ (A : Type) (g h : A → B), f ∘ g = f ∘ h → g = h) → Function.Injective f := by
  sorry

end OMA.S_mse_2177146
