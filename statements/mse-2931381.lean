import Mathlib

/-!
# f(x) = ax - 1, g(x) = (x+1)/3, f∘g = id: find a

The question asks for `a` when `f(x) = ax - 1`, `g(x) = (x+1)/3` and `f ∘ g` is the identity.
Formalized here: if `a * ((x+1)/3) - 1 = x` for all real `x`, then `a = 3`.

Source: https://math.stackexchange.com/questions/2931381
-/

namespace OMA.S_mse_2931381

theorem main : ∀ a : ℝ, (∀ x : ℝ, a * ((x + 1) / 3) - 1 = x) → a = 3 := by
  sorry

end OMA.S_mse_2931381
