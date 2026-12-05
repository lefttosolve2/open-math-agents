import Mathlib

/-!
# f ∘ g = f ∘ h does not imply g = h

The question asks to prove or disprove: for `f : A → B` and `g h : C → A`, if `f ∘ g = f ∘ h` then `g = h`.
Formalized here as the negation of the general claim (it is false: take `f` constant).

Source: https://math.stackexchange.com/questions/242099
-/

namespace OMA.S_mse_242099

theorem main : ¬ ∀ (A B C : Type) (f : A → B) (g h : C → A), f ∘ g = f ∘ h → g = h := by
  sorry

end OMA.S_mse_242099
